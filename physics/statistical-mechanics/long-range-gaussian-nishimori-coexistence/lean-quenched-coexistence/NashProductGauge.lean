import NashPhysical
open ProbabilityTheory MeasureTheory Filter Set
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (L R : E → V)

def posteriorWeight (m y : E→ℝ) (s : Spin V) : ℝ :=
  weight L R m y s / normalizer L R m y

lemma posteriorWeight_nonneg (m y : E→ℝ) (s : Spin V) : 0≤posteriorWeight L R m y s :=
  div_nonneg (Real.exp_pos _).le (normalizer_pos L R m y).le

lemma posteriorWeight_sum (m y : E→ℝ) : (∑ s : Spin V,posteriorWeight L R m y s)=1 := by
  unfold posteriorWeight
  rw [← Finset.sum_div]
  exact div_self (normalizer_pos L R m y).ne'

lemma posteriorWeight_measurable (m : E→ℝ) (s : Spin V) :
    Measurable (fun y=>posteriorWeight L R m y s) := by
  unfold posteriorWeight
  have mw (r : Spin V) : Measurable (fun y=>weight L R m y r) := by
    apply Measurable.exp
    unfold energy
    exact Finset.measurable_sum _ fun e _=> ((measurable_pi_apply e).const_mul _).mul measurable_const
  exact (mw s).div (Finset.measurable_sum _ fun r _=>mw r)

lemma posteriorWeight_gauge (m y : E→ℝ) (x s : Spin V) :
    posteriorWeight L R m y (gauge x s) =
      posteriorWeight L R m (observationsGauge L R x y) s := by
  simp only [posteriorWeight,weight,energy_gauge]
  rw [normalizer_gauge L R m y x]

lemma observationsGauge_gauge (x s : Spin V) (y : E→ℝ) :
    observationsGauge L R (gauge x s) y =
      observationsGauge L R s (observationsGauge L R x y) := by
  funext e
  simp only [observationsGauge,pair_gauge]
  ring

def postGaugeTest (m : E→ℝ) (F : (E→ℝ)→ℝ) (y : E→ℝ) : ℝ :=
  ∑ s : Spin V,posteriorWeight L R m y s * F (observationsGauge L R s y)

lemma postGaugeTest_measurable (m : E→ℝ) {F : (E→ℝ)→ℝ} (hF : Measurable F) :
    Measurable (postGaugeTest L R m F) :=
  Finset.measurable_sum _ (fun s _ =>
    (posteriorWeight_measurable L R m s).mul (hF.comp (observationsGauge_measurable L R s)))

lemma postGaugeTest_abs_le_one (m : E→ℝ) {F : (E→ℝ)→ℝ}
    (hF : ∀ y, |F y|≤1) (y : E→ℝ) : |postGaugeTest L R m F y|≤1 := by
  unfold postGaugeTest
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [← posteriorWeight_sum L R m y]
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul,abs_of_nonneg (posteriorWeight_nonneg L R m y s)]
  exact mul_le_of_le_one_right (posteriorWeight_nonneg L R m y s) (hF _)

lemma postGaugeTest_invariant (m : E→ℝ) (F : (E→ℝ)→ℝ) (x : Spin V) (y : E→ℝ) :
    postGaugeTest L R m F (observationsGauge L R x y) = postGaugeTest L R m F y := by
  unfold postGaugeTest
  rw [← Equiv.sum_comp (gauge x) (fun s=>posteriorWeight L R m y s * F (observationsGauge L R s y))]
  simp_rw [posteriorWeight_gauge, observationsGauge_gauge]

lemma likelihood_mul_posterior (m y : E→ℝ) (s : Spin V) :
    (∑ x : Spin V,likelihood L R m y x)*posteriorWeight L R m y s =
      likelihood L R m y s := by
  simp_rw [likelihood_factor]
  rw [← Finset.mul_sum]
  change (baselineDensity m y * normalizer L R m y) *
    (weight L R m y s / normalizer L R m y) = _
  field_simp [(normalizer_pos L R m y).ne']

lemma planted_posterior_resampling_test (m : E→ℝ) {F : Spin V→(E→ℝ)→ℝ}
    (hm : ∀ s,Measurable (F s)) (hb : ∀ s y,|F s y|≤1) :
    plantedMean L R m (fun _ y => ∑ s : Spin V, posteriorWeight L R m y s * F s y) =
      plantedMean L R m F := by
  rw [plantedMean_likelihood _ _ m _ _,plantedMean_likelihood _ _ m hm hb]
  · apply integral_congr_ae
    filter_upwards with y
    congr 1
    rw [← Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [← mul_assoc, likelihood_mul_posterior]
  · intro s
    exact Finset.measurable_sum _ fun x _=>(posteriorWeight_measurable L R m x).mul (hm x)
  · intro _ y
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [← posteriorWeight_sum L R m y]
    apply Finset.sum_le_sum
    intro s _
    rw [abs_mul,abs_of_nonneg (posteriorWeight_nonneg L R m y s)]
    exact mul_le_of_le_one_right (posteriorWeight_nonneg L R m y s) (hb _ _)

lemma planted_gauge_test (m : E→ℝ) {F : (E→ℝ)→ℝ} (hF : Measurable F) :
    plantedMean L R m (fun s y=>F (observationsGauge L R s y)) =
      ∫ y,F y ∂gaussianVector m := by
  unfold plantedMean
  have eq (s : Spin V) :
      (∫ y,F (observationsGauge L R s y) ∂plantedObservationLaw L R m s)=
        ∫ y,F y ∂gaussianVector m := by
    rw [← actual_gaussian_product_gauge L R m s,integral_map
      (observationsGauge_measurable L R s).aemeasurable hF.aestronglyMeasurable]
  simp_rw [eq]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The entire vector of standardized internal couplings after the Gibbs spin gauge
has the original independent Gaussian law: equality against every measurable unit test. -/
theorem finite_internal_product_gauge (m : E→ℝ) {F : (E→ℝ)→ℝ}
    (hF : Measurable F) (hb : ∀ y,|F y|≤1) :
    (∫ y,postGaugeTest L R m F y ∂gaussianVector m)=∫ y,F y ∂gaussianVector m := by
  rw [← planted_gauge_test L R m (postGaugeTest_measurable L R m hF)]
  simp_rw [postGaugeTest_invariant]
  calc
    _ = plantedMean L R m (fun s y=>F (observationsGauge L R s y)) :=
      planted_posterior_resampling_test L R m
        (fun s=>hF.comp (observationsGauge_measurable L R s)) (fun _ y=>hb _)
    _ = _ := planted_gauge_test L R m hF
#print axioms finite_internal_product_gauge

/-- Exact physical product law under the actual thermal Gibbs spin gauge, tested against
arbitrary measurable functions bounded by one. -/
theorem finite_physical_product_gauge (n : ℕ) (α β : ℝ) {F : (LocalEdge n→ℝ)→ℝ}
    (hF : Measurable F) (hb : ∀ y,|F y|≤1) :
    (∫ y,postGaugeTest edgeLeft edgeRight (fun _=>β) F y ∂physicalLaw n α β)
      =∫ y,F y ∂physicalLaw n α β := by
  let A (y : LocalEdge n→ℝ) e := amplitude α e*y e
  have ha := physicalLaw_actual n α β
  have e (y : LocalEdge n→ℝ) :
    postGaugeTest edgeLeft edgeRight (fun _=>β) F (A y) =
      postGaugeTest edgeLeft edgeRight (standardMean α β) (F ∘ A) y := by
    have ee (s : Spin (Fin n)) :
        energy edgeLeft edgeRight (fun _ => β) (A y) s =
          energy edgeLeft edgeRight (standardMean α β) y s := by
      unfold energy
      apply Finset.sum_congr rfl
      intro j _
      unfold A standardMean amplitude
      ring
    have oa (s : Spin (Fin n)) : observationsGauge edgeLeft edgeRight s (A y)=
        A (observationsGauge edgeLeft edgeRight s y) := by
      funext j; simp only [A,observationsGauge]; ring
    simp only [postGaugeTest,posteriorWeight,normalizer,weight,ee,oa,Function.comp_apply]
  rw [← ha.map_eq,integral_map ha.measurable.aemeasurable
    (postGaugeTest_measurable edgeLeft edgeRight (fun _=>β) hF).aestronglyMeasurable,
    integral_map ha.measurable.aemeasurable hF.aestronglyMeasurable]
  change (∫ y,postGaugeTest edgeLeft edgeRight (fun _=>β) F (A y) ∂gaussianVector (standardMean α β)) =
    ∫ y,F (A y) ∂gaussianVector (standardMean α β)
  simp_rw [e]
  exact finite_internal_product_gauge edgeLeft edgeRight _ (hF.comp ha.measurable) (fun x=>hb (A x))

#print axioms finite_physical_product_gauge
end NishimoriCoexistence
