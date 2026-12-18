import NashProduct

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Function
open scoped BigOperators NNReal ENNReal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (L R : E → V)

def plantedMean (m : E → ℝ) (F : Spin V → (E → ℝ) → ℝ) : ℝ :=
  (∑ s : Spin V, ∫ y, F s y ∂plantedObservationLaw L R m s)/(Fintype.card (Spin V):ℝ)

theorem integrate_actual_likelihood (m : E → ℝ) (s : Spin V) (F : (E → ℝ) → ℝ) :
    (∫ y, F y ∂plantedObservationLaw L R m s) = ∫ y, likelihood L R m y s * F y := by
  rw [actual_planted_product_density]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((likelihood_measurable L R m s).ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (likelihood_nonneg L R m _ s),smul_eq_mul]

theorem integrable_likelihood_mul (m : E → ℝ) (s : Spin V) {F : (E → ℝ) → ℝ}
    (hF : Measurable F) (hB : ∀ y, |F y|≤1) :
    Integrable (fun y => likelihood L R m y s*F y) := by
  apply (likelihood_integrable L R m s).mono' ((likelihood_measurable L R m s).mul hF).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (likelihood_nonneg L R m y s)]
  exact mul_le_of_le_one_right (likelihood_nonneg L R m y s) (hB y)

theorem plantedMean_likelihood (m : E → ℝ) {F : Spin V → (E → ℝ) → ℝ}
    (hF : ∀ s, Measurable (F s)) (hB : ∀ s y, |F s y|≤1) :
    plantedMean L R m F =
      ∫ y, (∑ s : Spin V, likelihood L R m y s * F s y)/(Fintype.card (Spin V):ℝ) := by
  unfold plantedMean
  simp_rw [integrate_actual_likelihood]
  rw [← integral_finset_sum _ (fun s _ => integrable_likelihood_mul L R m s (hF s) (hB s)),
    integral_div]

/-- Actual conditional likelihood identity, stated in its tested integral form.
The observation experiment is the true independent Gaussian product conditional on the
uniform planted spin. -/
theorem actual_posterior_test (m : E → ℝ) (i j : V) {g : (E → ℝ) → ℝ}
    (hg : Measurable g) (hB : ∀ y, |g y|≤1) :
    plantedMean L R m (fun s y => pair s i j*g y) =
      plantedMean L R m (fun _ y => gibbsPair L R m y i j*g y) := by
  rw [plantedMean_likelihood _ _ m (fun _ => measurable_const.mul hg)
    (fun s y => by rw [abs_mul,pair_abs,one_mul]; exact hB y)]
  rw [plantedMean_likelihood _ _ m (fun _ => (gibbsPair_measurable _ _ _ _ _).mul hg)]
  · apply integral_congr_ae
    filter_upwards with y
    let c : ℝ := (Fintype.card (Spin V) : ℝ)
    have A : (∑ s : Spin V, likelihood L R m y s * (pair s i j*g y)) =
        (∑ s : Spin V, likelihood L R m y s*pair s i j)*g y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    have B : (∑ s : Spin V, likelihood L R m y s*(gibbsPair L R m y i j*g y)) =
        (∑ s : Spin V, likelihood L R m y s)*(gibbsPair L R m y i j*g y) := by
      rw [Finset.sum_mul]
    change _/c = _/c
    rw [A,B]
    calc
      (∑ s : Spin V, likelihood L R m y s*pair s i j)*g y/c =
          ((∑ s : Spin V, likelihood L R m y s*pair s i j)/c)*g y := by ring
      _ = _ := by
        rw [density_posterior_pair L R m y i j]
        unfold obsDensity
        dsimp [c]
        ring
  · intro s y
    rw [abs_mul]
    exact mul_le_one₀ (gibbsPair_abs_le_one L R m y i j) (abs_nonneg _) (hB y)

theorem actual_nishimori_gauge_average (m : E → ℝ) (i j : V) :
    plantedMean L R m (fun s y => pair s i j*gibbsPair L R m y i j) =
      ∫ y, gibbsPair L R m y i j ∂gaussianVector m := by
  unfold plantedMean
  have E (s : Spin V) : (∫ y, pair s i j*gibbsPair L R m y i j ∂plantedObservationLaw L R m s)
      = ∫ y, gibbsPair L R m y i j ∂gaussianVector m := by
    simp_rw [gibbsPair_gauge]
    rw [← actual_gaussian_product_gauge L R m s, integral_map
      (observationsGauge_measurable L R s).aemeasurable
      (gibbsPair_measurable L R m i j).aestronglyMeasurable]
  simp_rw [E]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem actual_nishimori_second_moment (m : E → ℝ) (i j : V) :
    plantedMean L R m (fun _ y => (gibbsPair L R m y i j)^2) =
      ∫ y, gibbsPair L R m y i j ∂gaussianVector m := by
  simp_rw [pow_two]
  rw [← actual_posterior_test L R m i j (gibbsPair_measurable L R m i j) (fun _ => gibbsPair_abs_le_one L R m _ i j)]
  exact actual_nishimori_gauge_average L R m i j

#print axioms actual_posterior_test
#print axioms actual_nishimori_second_moment
