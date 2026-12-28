import RubinsteinDukeSimpleWalkMaximal
namespace RubinsteinDuke

def rdWalkBlockHit (η D:ℝ)(m:ℕ)(as:List Bool):ℕ→Prop
 | 0=>False
 | r+1=>rdWalkWordHit η D 0 (as.take m) ∨ rdWalkBlockHit η D m (as.drop m) r
noncomputable instance (η D:ℝ)(m:ℕ)(as:List Bool)(r:ℕ):Decidable (rdWalkBlockHit η D m as r):=Classical.propDecidable _

theorem rd_walk_block_hit_append (η D:ℝ)(m r:ℕ)(xs ys:List Bool)(h:xs.length=m):
    rdWalkBlockHit η D m (xs++ys) (r+1)↔rdWalkWordHit η D 0 xs ∨ rdWalkBlockHit η D m ys r:=by
  subst m
  simp [rdWalkBlockHit]

theorem rd_walk_block_union_bound (η D:ℝ)(hη:0<η)(hD:0<D)(m r:ℕ):
    rdSignWordExpectation (r*m) (fun as=>if rdWalkBlockHit η D m as r then 1 else 0)≤
      (r:ℝ)*(3*(m:ℝ)^2/(η^4*D^4)):=by
  let Q:=3*(m:ℝ)^2/(η^4*D^4)
  have hQ:0≤Q:=by dsimp [Q];positivity
  induction r with
  | zero=>simp [rdSignWordExpectation,rdWalkBlockHit]
  | succ r ih=>
    rw [Nat.succ_mul,add_comm (r*m) m,rd_sign_word_append_real]
    let f:=fun xs:List Bool=>if rdWalkWordHit η D 0 xs then (1:ℝ) else 0
    have H:∀ xs:List Bool,xs.length=m→
      rdSignWordExpectation (r*m) (fun ys=>if rdWalkBlockHit η D m (xs++ys) (r+1) then (1:ℝ) else 0)≤
      f xs+(r:ℝ)*Q:=by
      intro xs hx
      have HH:=rd_sign_word_mono (r*m)
        (fun ys=>if rdWalkBlockHit η D m (xs++ys) (r+1) then (1:ℝ) else 0)
        (fun ys=>f xs+(if rdWalkBlockHit η D m ys r then 1 else 0)) (fun ys _=>by
          change (if rdWalkBlockHit η D m (xs++ys) (r+1) then (1:ℝ) else 0)≤_
          simp only [rd_walk_block_hit_append _ _ _ _ _ _ hx]
          dsimp [f]
          by_cases h1:rdWalkWordHit η D 0 xs <;> by_cases h2:rdWalkBlockHit η D m ys r <;> simp [h1,h2])
      rw [rd_sign_word_add,rd_sign_word_constant] at HH
      exact HH.trans (add_le_add_left ih _)
    have HH:=rd_sign_word_mono m _ _ H
    rw [rd_sign_word_add,rd_sign_word_constant] at HH
    have HB:=rd_walk_zero_maximal_bound η D hη hD m
    change rdSignWordExpectation m f≤Q at HB
    change _≤((r+1:ℕ):ℝ)*Q
    push_cast
    exact HH.trans (by linarith)

noncomputable def rdWalkFullIncrementList (D:ℝ)(as:List Bool):List ℝ:=as.map (fun a=>(rdSign a:ℝ)/D)

theorem rd_walk_full_increment_sum (D:ℝ)(as:List Bool):
    (rdWalkFullIncrementList D as).sum=(rdSignWordTotal as:ℝ)/D:=by
  induction as with
  | nil=>simp [rdWalkFullIncrementList,rdSignWordTotal]
  | cons a as ih=>
    simp only [rdWalkFullIncrementList,List.map_cons,List.sum_cons,rdSignWordTotal,Int.cast_add,add_div]
    exact congrArg _ ih

theorem rd_real_increment_extrema_append (xs ys:List ℝ):
    (rdRealIncrementExtrema (xs++ys)).1=min (rdRealIncrementExtrema xs).1 (xs.sum+(rdRealIncrementExtrema ys).1) ∧
    (rdRealIncrementExtrema (xs++ys)).2=max (rdRealIncrementExtrema xs).2 (xs.sum+(rdRealIncrementExtrema ys).2):=by
  have H0:∀ zs:List ℝ,(rdRealIncrementExtrema zs).1≤0 ∧ 0≤(rdRealIncrementExtrema zs).2:=by
    intro zs;cases zs <;> simp [rdRealIncrementExtrema]
  induction xs with
  | nil=>simp [rdRealIncrementExtrema,min_eq_right (H0 ys).1,max_eq_right (H0 ys).2]
  | cons x xs ih=>
    simp only [List.cons_append,rdRealIncrementExtrema,List.sum_cons,ih.1,ih.2]
    rw [add_min,add_max]
    simp only [min_assoc,max_assoc,add_assoc,true_and]

theorem rd_walk_nohit_full_extrema (η D x:ℝ)(as:List Bool)(h:¬rdWalkWordHit η D x as):
    |x+(rdRealIncrementExtrema (rdWalkFullIncrementList D as)).1|≤η ∧
    |x+(rdRealIncrementExtrema (rdWalkFullIncrementList D as)).2|≤η:=by
  induction as generalizing x with
  | nil=>
    simp only [rdWalkFullIncrementList,List.map_nil,rdRealIncrementExtrema,add_zero]
    exact ⟨le_of_not_gt h,le_of_not_gt h⟩
  | cons a as ih=>
    have h1:|x|≤η:=le_of_not_gt ((not_or.mp h).1)
    have h2:=ih _ ((not_or.mp h).2)
    simp only [rdWalkFullIncrementList,List.map_cons,rdRealIncrementExtrema,add_min,add_max,add_zero,←add_assoc]
    constructor
    · exact abs_le.mpr ⟨le_min (abs_le.mp h1).1 (abs_le.mp h2.1).1,
        (min_le_left ..).trans (abs_le.mp h1).2⟩
    · exact abs_le.mpr ⟨(abs_le.mp h1).1.trans (le_max_left ..),max_le (abs_le.mp h1).2 (abs_le.mp h2.2).2⟩

theorem rd_walk_grid_good_extrema (η D:ℝ)(hη:0≤η)(m r:ℕ)(as:List Bool)(hlen:as.length=r*m)
    (h:¬rdWalkBlockHit η D m as r):
    |(rdRealIncrementExtrema (rdWalkFullIncrementList D as)).1-
      (rdRealIncrementExtrema (rdWalkGridIncrementList m D as r)).1|≤η ∧
    |(rdRealIncrementExtrema (rdWalkFullIncrementList D as)).2-
      (rdRealIncrementExtrema (rdWalkGridIncrementList m D as r)).2|≤η:=by
  induction r generalizing as with
  | zero=>
    have hnil:as=[]:=List.length_eq_zero_iff.mp (by simpa using hlen)
    subst as
    simp [rdWalkFullIncrementList,rdWalkGridIncrementList,rdRealIncrementExtrema,hη]
  | succ r ih=>
    let xs:=as.take m
    let ys:=as.drop m
    have h1:¬rdWalkWordHit η D 0 xs:=(not_or.mp h).1
    have h2:¬rdWalkBlockHit η D m ys r:=(not_or.mp h).2
    have hy:ys.length=r*m:=by dsimp [ys];rw [List.length_drop,hlen,Nat.succ_mul];omega
    have H1:=rd_walk_nohit_full_extrema η D 0 xs h1
    simp only [zero_add] at H1
    have H2:=ih ys hy h2
    have HA:=rd_real_increment_extrema_append (rdWalkFullIncrementList D xs) (rdWalkFullIncrementList D ys)
    have HE:rdWalkFullIncrementList D xs++rdWalkFullIncrementList D ys=rdWalkFullIncrementList D as:=by
      unfold rdWalkFullIncrementList;rw [←List.map_append,List.take_append_drop]
    rw [HE,rd_walk_full_increment_sum] at HA
    rw [HA.1,HA.2]
    change |min (rdRealIncrementExtrema (rdWalkFullIncrementList D xs)).1
      ((rdSignWordTotal xs:ℝ)/D+(rdRealIncrementExtrema (rdWalkFullIncrementList D ys)).1)-
      min 0 ((rdSignWordTotal xs:ℝ)/D+(rdRealIncrementExtrema (rdWalkGridIncrementList m D ys r)).1)|≤η ∧
      |max (rdRealIncrementExtrema (rdWalkFullIncrementList D xs)).2
      ((rdSignWordTotal xs:ℝ)/D+(rdRealIncrementExtrema (rdWalkFullIncrementList D ys)).2)-
      max 0 ((rdSignWordTotal xs:ℝ)/D+(rdRealIncrementExtrema (rdWalkGridIncrementList m D ys r)).2)|≤η
    constructor
    · apply rd_min_pair_error
      · simpa using H1.1
      · simpa only [add_sub_add_left_eq_sub] using H2.1
    · apply rd_max_pair_error
      · simpa using H1.2
      · simpa only [add_sub_add_left_eq_sub] using H2.2

theorem rd_walk_grid_good_span (η D:ℝ)(hη:0≤η)(m r:ℕ)(as:List Bool)(hlen:as.length=r*m)
    (h:¬rdWalkBlockHit η D m as r):
    |rdRealIncrementSpan (rdWalkFullIncrementList D as)-
      rdRealIncrementSpan (rdWalkGridIncrementList m D as r)|≤2*η:=by
  have H:=rd_walk_grid_good_extrema η D hη m r as hlen h
  unfold rdRealIncrementSpan
  have H1:=abs_le.mp H.1
  have H2:=abs_le.mp H.2
  rw [abs_le]
  constructor <;> linarith

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_walk_block_union_bound
#print axioms RubinsteinDuke.rd_walk_grid_good_span
