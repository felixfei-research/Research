import FA1FFrontMarkovLimit
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FA1FFront

def obsL1 (ρ : Measure State) (f : FrontContinuumObs) : ℝ := ∫ x,|f x| ∂ρ

lemma obsL1_add_le (ρ : Measure State) [IsFiniteMeasure ρ] (f g : FrontContinuumObs) :
    obsL1 ρ (f+g) ≤ obsL1 ρ f+obsL1 ρ g := by
  change (∫ x,(obsAbs (f+g)) x ∂ρ) ≤ (∫ x,(obsAbs f) x ∂ρ)+(∫ x,(obsAbs g) x ∂ρ)
  rw [← integral_add ((obsAbs f).integrable ρ) ((obsAbs g).integrable ρ)]
  exact integral_mono ((obsAbs (f+g)).integrable ρ)
    (((obsAbs f).integrable ρ).add ((obsAbs g).integrable ρ)) (fun x=>abs_add_le _ _)

lemma actual_markov_time_displacement_subadditive {q s t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (f : FrontContinuumObs) :
    obsL1 ρ (actualFrontOperator hq hQ (add_nonneg hs ht) f-f) ≤
      obsL1 ρ (actualFrontOperator hq hQ hs f-f) +
        obsL1 ρ (actualFrontOperator hq hQ ht f-f) := by
  rw [actualFrontOperator_semigroup hq hQ hs ht f]
  have E : actualFrontOperator hq hQ hs (actualFrontOperator hq hQ ht f)-f =
      actualFrontOperator hq hQ hs (actualFrontOperator hq hQ ht f-f) +
        (actualFrontOperator hq hQ hs f-f) := by
    rw [actual_markov_sub]
    abel
  rw [E]
  exact (obsL1_add_le ρ _ _).trans (by
    rw [add_comm]
    exact add_le_add le_rfl (actual_front_L1_contraction hq hQ hs ρ hρ _))

lemma actual_markov_displacement_iterate {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ρ : Measure State) [IsProbabilityMeasure ρ] (hρ : StationaryFront q ρ)
    (f : FrontContinuumObs) (n : ℕ) :
    obsL1 ρ (actualFrontOperator hq hQ (mul_nonneg (Nat.cast_nonneg n) ht) f-f) ≤
      (n:ℝ)*obsL1 ρ (actualFrontOperator hq hQ ht f-f) := by
  induction n with
  | zero =>
    simp [actual_markov_zero_time,obsL1]
  | succ n ih =>
    have E : (n.succ:ℝ)*t=(n:ℝ)*t+t := by push_cast; ring
    let Q (r : ℝ) (hr : 0≤r) := obsL1 ρ (actualFrontOperator hq hQ hr f-f)
    change Q _ _ ≤ _
    have H := actual_markov_time_displacement_subadditive hq hQ (mul_nonneg (Nat.cast_nonneg n) ht)
      ht ρ hρ f
    calc
      _ = Q ((n:ℝ)*t+t) (add_nonneg (mul_nonneg (Nat.cast_nonneg n) ht) ht) := by
        congr 1
      _ ≤ _ := H.trans (by push_cast; nlinarith only [ih])

lemma actual_markov_small_displacement (m : ℕ) {q : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (f : FrontContinuumObs) (hf : prefixObservable m f) :
    ∃ K : ℝ, 0≤K ∧ ∀ t (ht : 0≤t), t≤1/4 →
      obsL1 ρ (actualFrontOperator hq hQ ht f-f) ≤
        t*(∫ x,|frontGenerator m q f x| ∂ρ)+K*t^2 := by
  obtain ⟨K,hK,H⟩ := actual_front_generator_uniform_expansion m hq hQ f hf
  refine ⟨K,hK,fun t ht ht' => ?_⟩
  let g := BoundedContinuousFunction.mkOfCompact
    ⟨frontGenerator m q f,continuous_of_prefixObservable (frontGenerator_prefix m q f hf)⟩
  have F (x : State) : |actualFrontOperator hq hQ ht f x-f x| ≤ t*|g x|+K*t^2 := by
    have E : actualFrontOperator hq hQ ht f x-f x =
        (actualFrontOperator hq hQ ht f x-f x-t*g x)+t*g x := by ring
    rw [E]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ht]
    exact by
      rw [add_comm (t*|g x|)]
      exact add_le_add (H t ht ht' x) le_rfl
  have Hi := integral_mono ((obsAbs (actualFrontOperator hq hQ ht f-f)).integrable ρ)
    ((((obsAbs g).integrable ρ).const_mul t).add (integrable_const (K*t^2))) F
  change obsL1 ρ (actualFrontOperator hq hQ ht f - f) ≤ ∫ x, t*(obsAbs g) x + K*t^2 ∂ρ at Hi
  rw [integral_add (((obsAbs g).integrable ρ).const_mul t) (integrable_const (K*t^2)),
    integral_const_mul,integral_const] at Hi
  simpa only [measureReal_univ_eq_one,one_smul] using Hi

/-- For each actual cylinder, the true stationary semigroup displacement in
L¹ is bounded by time times the stationary L¹ norm of its literal generator. -/
theorem actual_front_generator_L1_bound (m : ℕ) {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (ρ : Measure State) [IsProbabilityMeasure ρ]
    (hρ : StationaryFront q ρ) (f : FrontContinuumObs) (hf : prefixObservable m f) :
    obsL1 ρ (actualFrontOperator hq hQ ht f-f) ≤ t*(∫ x, |frontGenerator m q f x| ∂ρ) := by
  obtain ⟨K,hK,H⟩ := actual_markov_small_displacement m hq hQ ρ f hf
  let δ (n : ℕ) := t/(n+1:ℝ)
  have δpos (n) : 0≤δ n := div_nonneg ht (by positivity)
  have Hδ : Tendsto δ atTop (𝓝 0) := by
    dsimp [δ]
    simpa [Function.comp_def,Nat.cast_add,div_eq_mul_inv] using
      (tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul t
  have HR : Tendsto (fun n => t*(∫ x, |frontGenerator m q f x| ∂ρ)+K*t*δ n) atTop
      (𝓝 (t*(∫ x, |frontGenerator m q f x| ∂ρ))) := by
    simpa using tendsto_const_nhds.add (Hδ.const_mul (K*t))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds HR
  filter_upwards [Hδ.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n hn
  have E : ((n+1:ℕ):ℝ)*δ n=t := by
    unfold δ
    push_cast
    field_simp
  have HC := actual_markov_displacement_iterate hq hQ (δpos n) ρ hρ f (n+1)
  let Q (r : ℝ) (hr : 0≤r) := obsL1 ρ (actualFrontOperator hq hQ hr f-f)
  change Q _ _ ≤ _ at HC
  have HEQ : Q t ht = Q (((n+1:ℕ):ℝ)*δ n) (mul_nonneg (Nat.cast_nonneg _) (δpos n)) := by
    congr 1
    exact E.symm
  change Q t ht ≤ _
  rw [HEQ]
  refine HC.trans ((mul_le_mul_of_nonneg_left (H (δ n) (δpos n) hn.le) (Nat.cast_nonneg _)).trans_eq ?_)
  calc
    _ = ((n+1:ℕ):ℝ)*δ n*(∫ x,|frontGenerator m q f x| ∂ρ) +
      K*(((n+1:ℕ):ℝ)*δ n)*δ n := by ring
    _ = _ := by rw [E]

#print axioms actual_front_generator_L1_bound
end FA1FFront
