import RubinsteinDukeNativeBlockMaximal
open Finset
namespace RubinsteinDuke

theorem rd_current_word_nohit_prefix {n:ℕ}(d η:ℝ)(X:RDCurrentState n)(as:List (RDAttempt n))
    (h:¬rdCurrentWordHit d η X as)(j:ℕ):
    |rdCurrentScale n (rdAugmentedWordEnd d X (as.take j))|≤η:=by
  induction as generalizing X j with
  | nil=>simpa [rdAugmentedWordEnd] using (le_of_not_gt h : |rdCurrentScale n X|≤η)
  | cons a as ih=>
    cases j with
    | zero=>exact le_of_not_gt (not_or.mp h).1
    | succ j=>
      simp only [List.take_succ_cons,rdAugmentedWordEnd]
      exact ih _ (not_or.mp h).2 j

theorem rd_weighted_word_total_append {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    rdWeightedWordTotal d S (xs++ys)=rdWeightedWordTotal d S xs+
      rdWeightedWordTotal d (rdNativeOccupationEnd S xs) ys:=by
  induction xs generalizing S with
  | nil=>simp [rdWeightedWordTotal,rdNativeOccupationEnd]
  | cons a as ih=>simp [rdWeightedWordTotal,rdNativeOccupationEnd,ih];ring

noncomputable def rdScaledWordVertex {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n))(j:ℕ):ℝ:=
    rdWeightedWordTotal d S (as.take j)/rdLength n

theorem rd_scaled_word_vertex_zero {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdScaledWordVertex d S as 0=0:=by simp [rdScaledWordVertex,rdWeightedWordTotal]

theorem rd_scaled_word_vertex_add {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n))(i j:ℕ):
    rdScaledWordVertex d S as (i+j)=rdScaledWordVertex d S as i+
      rdScaledWordVertex d (rdNativeOccupationEnd S (as.take i)) (as.drop i) j:=by
  unfold rdScaledWordVertex
  rw [List.take_add,rd_weighted_word_total_append,add_div]

theorem rd_native_nohit_vertex_bound {n:ℕ}(d η:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdCurrentWordHit d η ⟨S,0,0⟩ as)(j:ℕ):
    |rdScaledWordVertex d S as j|≤η:=by
  have H:=rd_current_word_nohit_prefix d η (⟨S,0,0⟩:RDCurrentState n) as h j
  simpa [rdCurrentScale,rd_augmented_word_current,rdScaledWordVertex] using H

/-- On the actual good block event, every vertex of each block is
within η of that block's first vertex. -/
theorem rd_native_block_good_vertex_bound {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(h:¬rdNativeBlockMaxHit d η m S as r)
    (b j:ℕ)(hb:b<r)(hj:j≤m):
    |rdScaledWordVertex d S as (b*m+j)-rdScaledWordVertex d S as (b*m)|≤η:=by
  induction r generalizing S as b with
  | zero=>omega
  | succ r ih=>
    have hfirst:¬rdCurrentWordHit d η ⟨S,0,0⟩ (as.take m):=(not_or.mp h).1
    have hrest:¬rdNativeBlockMaxHit d η m (rdNativeOccupationEnd S (as.take m)) (as.drop m) r:=(not_or.mp h).2
    cases b with
    | zero=>
      simp only [zero_mul,zero_add,rd_scaled_word_vertex_zero,sub_zero]
      have H:=rd_native_nohit_vertex_bound d η S (as.take m) hfirst j
      simpa [rdScaledWordVertex,List.take_take,min_eq_left hj] using H
    | succ b=>
      have H:=ih _ _ hrest b (by omega)
      rw [Nat.succ_mul,add_comm (b*m) m,add_assoc,rd_scaled_word_vertex_add d S as m (b*m+j),rd_scaled_word_vertex_add d S as m (b*m)]
      rw [show rdScaledWordVertex d S as m+
        rdScaledWordVertex d (rdNativeOccupationEnd S (as.take m)) (as.drop m) (b*m+j)-
        (rdScaledWordVertex d S as m+rdScaledWordVertex d (rdNativeOccupationEnd S (as.take m)) (as.drop m) (b*m))=
        rdScaledWordVertex d (rdNativeOccupationEnd S (as.take m)) (as.drop m) (b*m+j)-
        rdScaledWordVertex d (rdNativeOccupationEnd S (as.take m)) (as.drop m) (b*m) by ring]
      exact H

/-- Polygonal interpolation between consecutive actual word vertices.
The real local fraction is constrained to the unit interval in the
following theorems. -/
noncomputable def rdScaledWordPolygon {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (j:ℕ)(t:ℝ):ℝ:=(1-t)*rdScaledWordVertex d S as j+t*rdScaledWordVertex d S as (j+1)

theorem rd_polygon_convex_band (A B C η t:ℝ)(ht:0≤t)(ht1:t≤1)
    (hA:|A-C|≤η)(hB:|B-C|≤η):
    |(1-t)*A+t*B-C|≤η:=by
  rw [show (1-t)*A+t*B-C=(1-t)*(A-C)+t*(B-C) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht]
  calc
    _≤(1-t)*η+t*η:=add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left hB ht)
    _=_:=by ring

theorem rd_native_block_good_polygon_bound {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(h:¬rdNativeBlockMaxHit d η m S as r)
    (b j:ℕ)(hb:b<r)(hj:j<m)(t:ℝ)(ht:0≤t)(ht1:t≤1):
    |rdScaledWordPolygon d S as (b*m+j) t-rdScaledWordVertex d S as (b*m)|≤η:=by
  unfold rdScaledWordPolygon
  rw [Nat.add_assoc]
  apply rd_polygon_convex_band _ _ _ _ _ ht ht1
  · exact rd_native_block_good_vertex_bound d η m r S as h b j hb hj.le
  · exact rd_native_block_good_vertex_bound d η m r S as h b (j+1) hb (by omega)

theorem rd_native_same_block_polygon_oscillation {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(h:¬rdNativeBlockMaxHit d η m S as r)
    (b i j:ℕ)(hb:b<r)(hi:i<m)(hj:j<m)(s t:ℝ)
    (hs:0≤s)(hs1:s≤1)(ht:0≤t)(ht1:t≤1):
    |rdScaledWordPolygon d S as (b*m+i) s-rdScaledWordPolygon d S as (b*m+j) t|≤2*η:=by
  have H1:=rd_native_block_good_polygon_bound d η m r S as h b i hb hi s hs hs1
  have H2:=rd_native_block_good_polygon_bound d η m r S as h b j hb hj t ht ht1
  rw [abs_le] at H1 H2 ⊢
  constructor <;> linarith [H1.1,H1.2,H2.1,H2.2]

theorem rd_native_adjacent_block_polygon_oscillation {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(h:¬rdNativeBlockMaxHit d η m S as r)
    (b i j:ℕ)(hb:b+1<r)(hi:i<m)(hj:j<m)(s t:ℝ)
    (hs:0≤s)(hs1:s≤1)(ht:0≤t)(ht1:t≤1):
    |rdScaledWordPolygon d S as (b*m+i) s-rdScaledWordPolygon d S as ((b+1)*m+j) t|≤3*η:=by
  have H1:=rd_native_block_good_polygon_bound d η m r S as h b i (by omega) hi s hs hs1
  have H2:=rd_native_block_good_polygon_bound d η m r S as h (b+1) j hb hj t ht ht1
  have H3:=rd_native_block_good_vertex_bound d η m r S as h b m (by omega) (le_refl m)
  rw [←Nat.succ_mul] at H3
  rw [abs_le] at H1 H2 H3 ⊢
  constructor <;> linarith [H1.1,H1.2,H2.1,H2.2,H3.1,H3.2]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_block_good_vertex_bound
#print axioms RubinsteinDuke.rd_native_block_good_polygon_bound
#print axioms RubinsteinDuke.rd_native_same_block_polygon_oscillation
#print axioms RubinsteinDuke.rd_native_adjacent_block_polygon_oscillation
