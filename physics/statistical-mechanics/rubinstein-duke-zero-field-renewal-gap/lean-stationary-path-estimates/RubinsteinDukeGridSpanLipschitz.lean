import RubinsteinDukeCompactSineApproximation
namespace RubinsteinDuke

theorem rd_list_distance_nonnegative (xs ys:List ℝ):0≤rdListDistance xs ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [rdListDistance]
  | cons x xs ih=>cases ys <;> simp [rdListDistance,add_nonneg,abs_nonneg,ih]

theorem rd_real_increment_extrema_lipschitz (xs ys:List ℝ)(h:xs.length=ys.length):
    |(rdRealIncrementExtrema xs).1-(rdRealIncrementExtrema ys).1|≤rdListDistance xs ys ∧
    |(rdRealIncrementExtrema xs).2-(rdRealIncrementExtrema ys).2|≤rdListDistance xs ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all [rdRealIncrementExtrema,rdListDistance]
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have H:=ih ys h
      have hD:0≤|x-y|+rdListDistance xs ys:=add_nonneg (abs_nonneg _) (rd_list_distance_nonnegative _ _)
      simp only [rdRealIncrementExtrema,rdListDistance]
      constructor
      · apply rd_min_pair_error
        · simpa using hD
        · rw [show x+(rdRealIncrementExtrema xs).1-(y+(rdRealIncrementExtrema ys).1)=
            (x-y)+((rdRealIncrementExtrema xs).1-(rdRealIncrementExtrema ys).1) by ring]
          exact (abs_add_le _ _).trans (add_le_add_left H.1 _)
      · apply rd_max_pair_error
        · simpa using hD
        · rw [show x+(rdRealIncrementExtrema xs).2-(y+(rdRealIncrementExtrema ys).2)=
            (x-y)+((rdRealIncrementExtrema xs).2-(rdRealIncrementExtrema ys).2) by ring]
          exact (abs_add_le _ _).trans (add_le_add_left H.2 _)

theorem rd_real_increment_span_nonnegative (xs:List ℝ):0≤rdRealIncrementSpan xs:=by
  cases xs with
  | nil=>simp [rdRealIncrementSpan,rdRealIncrementExtrema]
  | cons x xs=>
    unfold rdRealIncrementSpan rdRealIncrementExtrema
    linarith [min_le_left (0:ℝ) (x+(rdRealIncrementExtrema xs).1),
      le_max_left (0:ℝ) (x+(rdRealIncrementExtrema xs).2)]

theorem rd_real_increment_span_lipschitz (xs ys:List ℝ)(h:xs.length=ys.length):
    |rdRealIncrementSpan xs-rdRealIncrementSpan ys|≤2*rdListDistance xs ys:=by
  have H:=rd_real_increment_extrema_lipschitz xs ys h
  unfold rdRealIncrementSpan
  rw [show (rdRealIncrementExtrema xs).2-(rdRealIncrementExtrema xs).1-
      ((rdRealIncrementExtrema ys).2-(rdRealIncrementExtrema ys).1)=
      ((rdRealIncrementExtrema xs).2-(rdRealIncrementExtrema ys).2)-
      ((rdRealIncrementExtrema xs).1-(rdRealIncrementExtrema ys).1) by ring]
  exact (abs_sub _ _).trans ((add_le_add H.2 H.1).trans_eq (by ring))

noncomputable def rdGridPositivePartTest (ρ:ℝ)(xs:List ℝ):ℝ:=max 0 (ρ-rdRealIncrementSpan xs)/ρ

theorem rd_grid_positive_part_range (ρ:ℝ)(hρ:0<ρ)(xs:List ℝ):
    0≤rdGridPositivePartTest ρ xs ∧ rdGridPositivePartTest ρ xs≤1:=by
  unfold rdGridPositivePartTest
  refine ⟨div_nonneg (le_max_left ..) hρ.le,(div_le_one₀ hρ).mpr ?_⟩
  exact max_le hρ.le (by linarith [rd_real_increment_span_nonnegative xs])

theorem rd_grid_positive_part_lipschitz (ρ:ℝ)(hρ:0<ρ)(xs ys:List ℝ)(h:xs.length=ys.length):
    |rdGridPositivePartTest ρ xs-rdGridPositivePartTest ρ ys|≤(2/ρ)*rdListDistance xs ys:=by
  unfold rdGridPositivePartTest
  rw [←sub_div,abs_div,abs_of_pos hρ]
  have H:=rd_real_increment_span_lipschitz xs ys h
  have H2:|(ρ-rdRealIncrementSpan xs)-(ρ-rdRealIncrementSpan ys)|≤2*rdListDistance xs ys:=by
    rw [show ρ-rdRealIncrementSpan xs-(ρ-rdRealIncrementSpan ys)= -(rdRealIncrementSpan xs-rdRealIncrementSpan ys) by ring,abs_neg]
    exact H
  have H3:=rd_max_pair_error 0 (ρ-rdRealIncrementSpan xs) 0 (ρ-rdRealIncrementSpan ys) _ (by
    simp [rd_list_distance_nonnegative]) H2
  exact (div_le_div_of_nonneg_right H3 hρ.le).trans_eq (by ring)

theorem rd_native_grid_nohit_increment_bound {n:ℕ}(d R:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdNativeBlockMaxHit d R m S as r):
    ∀ x∈rdNativeGridIncrementList d m S as r,|x|≤R:=by
  induction r generalizing S as with
  | zero=>simp [rdNativeGridIncrementList]
  | succ r ih=>
    have h1:¬rdCurrentWordHit d R ⟨S,0,0⟩ (as.take m):=fun hh=>h (Or.inl hh)
    have h2:¬rdNativeBlockMaxHit d R m (rdNativeOccupationEnd S (as.take m)) (as.drop m) r:=fun hh=>h (Or.inr hh)
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      have H:=rd_native_nohit_vertex_bound d R S (as.take m) h1 m
      simpa [rdScaledWordVertex,List.take_take] using H
    · exact ih _ _ h2 x hx

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_real_increment_span_lipschitz
#print axioms RubinsteinDuke.rd_grid_positive_part_lipschitz
#print axioms RubinsteinDuke.rd_native_grid_nohit_increment_bound
