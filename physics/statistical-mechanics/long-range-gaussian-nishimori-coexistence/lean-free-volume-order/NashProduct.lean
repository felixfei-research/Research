import NashPlant
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Function
open scoped BigOperators ENNReal NNReal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (L R : E → V)

def gaussianVector (m : E → ℝ) : Measure (E → ℝ) := Measure.pi fun e => gaussianReal (m e) 1

instance gaussianVector_prob (m : E → ℝ) : IsProbabilityMeasure (gaussianVector m) := by
  unfold gaussianVector
  infer_instance

def plantedObservationLaw (m : E → ℝ) (s : Spin V) : Measure (E → ℝ) :=
  gaussianVector (fun e => m e*pair s (L e) (R e))

instance (m : E → ℝ) (s : Spin V) : IsProbabilityMeasure (plantedObservationLaw L R m s) := by
  unfold plantedObservationLaw
  infer_instance

theorem likelihood_nonneg (m y : E → ℝ) (s : Spin V) :
    0 ≤ likelihood L R m y s := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem likelihood_measurable (m : E → ℝ) (s : Spin V) :
    Measurable (fun y => likelihood L R m y s) := by
  unfold likelihood
  exact Finset.measurable_prod _ (fun e _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply e))

theorem likelihood_integrable (m : E → ℝ) (s : Spin V) :
    Integrable (fun y => likelihood L R m y s) (volume : Measure (E → ℝ)) := by
  unfold likelihood
  change Integrable _ (Measure.pi fun _ => volume)
  exact Integrable.fintype_prod fun e => integrable_gaussianPDFReal _ _

theorem actual_planted_product_density (m : E → ℝ) (s : Spin V) :
    plantedObservationLaw L R m s =
      (volume : Measure (E → ℝ)).withDensity (fun y => ENNReal.ofReal (likelihood L R m y s)) := by
  unfold plantedObservationLaw gaussianVector
  apply Measure.pi_eq
  intro S hS
  let G (e : E) (z : ℝ) := gaussianPDFReal (m e*pair s (L e) (R e)) 1 z
  have IG (e : E) : Integrable (G e) (volume.restrict (S e)) :=
    (integrable_gaussianPDFReal _ _).integrableOn
  rw [withDensity_apply _ (.univ_pi hS)]
  change (∫⁻ y in Set.univ.pi S, ENNReal.ofReal (∏ e, G e (y e))
      ∂(Measure.pi fun _ => volume)) = _
  rw [Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod IG)
    (Filter.Eventually.of_forall (fun y => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply Finset.prod_congr rfl
  intro e _
  rw [ofReal_integral_eq_lintegral_ofReal (IG e) (Filter.Eventually.of_forall (gaussianPDFReal_nonneg _ _)),
    gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ (hS e)]
  rfl

theorem observationsGauge_measurable (s : Spin V) : Measurable (observationsGauge L R s) := by
  apply measurable_pi_lambda
  intro e
  exact (measurable_pi_apply e).const_mul _

theorem actual_gaussian_product_gauge (m : E → ℝ) (s : Spin V) :
    (plantedObservationLaw L R m s).map (observationsGauge L R s) = gaussianVector m := by
  unfold plantedObservationLaw gaussianVector observationsGauge
  have (e : E) : IsProbabilityMeasure ((gaussianReal (m e*pair s (L e) (R e)) 1).map
      (fun z => pair s (L e) (R e)*z)) := by
    apply Measure.isProbabilityMeasure_map
    exact (measurable_id.const_mul _).aemeasurable
  rw [Measure.pi_map_pi (f := fun e z => pair s (L e) (R e)*z) (fun i => (measurable_id.const_mul _).aemeasurable)]
  congr with e
  rw [gaussianReal_map_const_mul]
  have H := pair_sq s (L e) (R e)
  have A : pair s (L e) (R e)*(m e*pair s (L e) (R e)) = m e := by
    linear_combination m e*H
  rw [A]
  have B : (⟨(pair s (L e) (R e))^2,sq_nonneg _⟩ : ℝ≥0) = 1 := NNReal.eq H
  rw [B,mul_one]

theorem gibbsPair_abs_le_one (m y : E → ℝ) (i j : V) : |gibbsPair L R m y i j| ≤ 1 := by
  unfold gibbsPair
  have h := normalizer_pos L R m y
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro s hs
  unfold weight
  rw [abs_mul,abs_of_pos (Real.exp_pos _),pair_abs,mul_one]

theorem gibbsPair_measurable (m : E → ℝ) (i j : V) :
    Measurable (fun y => gibbsPair L R m y i j) := by
  unfold gibbsPair normalizer weight energy
  fun_prop

#print axioms actual_planted_product_density
#print axioms actual_gaussian_product_gauge
