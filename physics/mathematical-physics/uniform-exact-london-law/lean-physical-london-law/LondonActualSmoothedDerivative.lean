import LondonActualSmoothedDefectBudget
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_blob_integrable (ζ:E→ℝ)(y:E){T:ℝ}(hT:0<T)(hζ:Integrable ζ μ):
    Integrable (londonBlob ζ y T) μ:=by
  have h:=hζ.comp_smul (inv_ne_zero hT.ne')
  have h1:Integrable (fun x=>ζ (T⁻¹ • (x-y))) μ:=by
    simpa [Function.comp_def] using h.comp_sub_right y
  exact h1.const_mul _

/-- Translation of the actual blob convolution to its fixed kernel. -/
theorem actual_london_smoothed_fixed_kernel (ζ Φ:E→ℝ)(T:ℝ)(u:E):
    londonSmoothedComponent μ ζ T Φ u=
      ∫ z,londonBlob ζ 0 T z*Φ (u+z) ∂μ:=by
  unfold londonSmoothedComponent
  rw [←integral_add_left_eq_self u (μ:=μ) (f:=fun x=>londonBlob ζ u T x*Φ x)]
  simp [londonBlob,add_sub_cancel_left]

/-- Differentiate the literal translated potential convolution along an
actual physical straight line. The defect potential is C¹, bounded,
with bounded true gradient; both are explicit assumptions here. -/
theorem actual_london_smoothed_line_derivative
    (ζ Φ:E→ℝ)(grad:E→E)(hζ:Continuous ζ)(hζint:Integrable ζ μ)
    {T:ℝ}(hT:0<T)(hΦ:Continuous Φ)(hgrad:Continuous grad)
    (hDeriv:∀x,HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀x,‖Φ x‖≤B)(hGBound:∀x,‖grad x‖≤C)
    (u v:E)(t:ℝ):
    HasDerivAt (fun a:ℝ=>londonSmoothedComponent μ ζ T Φ (u+a • v))
      (∫ x,londonBlob ζ (u+t • v) T x*inner ℝ (grad x) v ∂μ) t := by
  let k:=londonBlob ζ 0 T
  have hk:Integrable k μ:=actual_london_blob_integrable μ ζ 0 hT hζint
  have hkc:Continuous k:=by unfold k londonBlob;fun_prop
  let A:=fun a:ℝ=>fun z:E=>k z*Φ (u+a • v+z)
  let A':=fun a:ℝ=>fun z:E=>k z*inner ℝ (grad (u+a • v+z)) v
  have hm(a:ℝ):AEStronglyMeasurable (A a) μ:=by
    apply Continuous.aestronglyMeasurable
    unfold A
    fun_prop
  have hmi:Integrable (A t) μ:=by
    apply (hk.norm.mul_const B).mono' (hm t)
    apply Filter.Eventually.of_forall
    intro z
    unfold A
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound _) (norm_nonneg _)
  have hm':AEStronglyMeasurable (A' t) μ:=by
    apply Continuous.aestronglyMeasurable
    unfold A'
    fun_prop
  have hbi:Integrable (fun z=>‖k z‖*(C*‖v‖)) μ:=hk.norm.mul_const _
  have hbd:∀ᵐ z ∂μ,∀a∈ball t (1:ℝ),‖A' a z‖≤‖k z‖*(C*‖v‖):=by
    apply Filter.Eventually.of_forall
    intro z a _
    unfold A'
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hGBound _) (norm_nonneg _))) (norm_nonneg _)
  have hdiff:∀ᵐ z ∂μ,∀a∈ball t (1:ℝ),HasDerivAt (fun q=>A q z) (A' a z) a:=by
    apply Filter.Eventually.of_forall
    intro z a ha
    have hLine:HasDerivAt (fun q:ℝ=>u+q • v+z) v a:=by
      simpa using (((hasDerivAt_id a).smul_const v).const_add u).add_const z
    have D:HasDerivAt (fun q:ℝ=>Φ (u+q • v+z)) (inner ℝ (grad (u+a • v+z)) v) a:=
      (hDeriv _).comp_hasDerivAt a hLine
    exact D.const_mul (k z)
  have H:HasDerivAt (fun a=>∫z,A a z ∂μ) (∫z,A' t z ∂μ) t:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num:0<(1:ℝ))
      (Filter.Eventually.of_forall hm) hmi hm' hbd hbi hdiff).2
  have h1:(fun a:ℝ=>∫ z,A a z ∂μ)=(fun a:ℝ=>londonSmoothedComponent μ ζ T Φ (u+a • v)):=by
    funext a
    rw [actual_london_smoothed_fixed_kernel]
  have h2:(∫z,A' t z ∂μ)=∫ x,londonBlob ζ (u+t • v) T x*inner ℝ (grad x) v ∂μ :=by
    rw [←actual_london_smoothed_fixed_kernel μ ζ (fun x=>inner ℝ (grad x) v) T (u+t • v)]
    rfl
  rwa [h1,h2] at H

#print axioms actual_london_blob_integrable
#print axioms actual_london_smoothed_fixed_kernel
#print axioms actual_london_smoothed_line_derivative
end
end LondonLower
