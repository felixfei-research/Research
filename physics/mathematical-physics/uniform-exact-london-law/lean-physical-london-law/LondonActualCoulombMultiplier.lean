import LondonActualDisjointDipoleField
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace LondonLower
noncomputable section
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {K:Type*} [Fintype K]

/-- Exact squared length of a complex coordinate vector. -/
def londonComplexSq (v:K→ℂ):ℝ:=∑k,((v k).re^2+(v k).im^2)

/-- Coulomb longitudinal multiplier (the zero frequency is set to
zero, which does not change the physical Lebesgue integral). -/
def londonLongitudinalSq (ξ:K→ℝ)(v:K→ℂ):ℝ:=
  ((∑ k,ξ k*(v k).re)^2+(∑ k,ξ k*(v k).im)^2)/(∑k,(ξ k)^2)

theorem actual_london_longitudinal_le (ξ:K→ℝ)(v:K→ℂ):
    0≤londonLongitudinalSq ξ v ∧ londonLongitudinalSq ξ v≤londonComplexSq v:=by
  unfold londonLongitudinalSq londonComplexSq
  have hξ:0≤∑ k,(ξ k)^2:=Finset.sum_nonneg (fun k _=>sq_nonneg _)
  refine ⟨div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hξ,?_⟩
  by_cases h0:(∑ k,(ξ k)^2)=0
  · rw [h0,div_zero]
    exact Finset.sum_nonneg (fun k _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hP:0<(∑ k,(ξ k)^2):=lt_of_le_of_ne hξ (Ne.symm h0)
  apply (div_le_iff₀ hP).2
  have hR:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ (fun k=>(v k).re)
  have hI:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ (fun k=>(v k).im)
  rw [Finset.sum_add_distrib]
  nlinarith only [hR,hI]

variable {E:Type*} [MeasurableSpace E] (μ:Measure E)

/-- Literal unitary-normalized 3-dimensional Fourier component integral,
in supplied orthonormal coordinates. Classical Plancherel for the
physical chart is a named input to the following estimate. -/
def londonFourierComponent (coord:E→Fin 3→ℝ)(F:E→Fin 3→ℝ)(ξ:E)(k:Fin 3):ℂ:=
  ((Real.sqrt ((2*Real.pi)^3))⁻¹:ℝ) •
    ∫ x,(F x k:ℂ)*Complex.exp (-Complex.I*((∑ j,coord x j*coord ξ j):ℝ)) ∂μ

def londonFourierCoulomb (coord:E→Fin 3→ℝ)(F:E→Fin 3→ℝ):ℝ:=
  (2*Real.pi)*(∫ ξ,londonLongitudinalSq (coord ξ) (londonFourierComponent μ coord F ξ) ∂μ)

/-- Actual projection multiplier up to physical Plancherel realization:
positive Coulomb energy is at most 2π times spatial vector field L². -/
theorem actual_london_fourier_coulomb_bound (coord:E→Fin 3→ℝ)(F:E→Fin 3→ℝ)
    (hInt:∀k,Integrable (fun ξ=>(londonFourierComponent μ coord F ξ k).re^2+
      (londonFourierComponent μ coord F ξ k).im^2) μ)
    (hMeas:AEStronglyMeasurable (fun ξ=>londonLongitudinalSq (coord ξ)
      (londonFourierComponent μ coord F ξ)) μ)
    (hPlan:∀k,(∫ ξ,(londonFourierComponent μ coord F ξ k).re^2+
      (londonFourierComponent μ coord F ξ k).im^2 ∂μ)=∫ x,(F x k)^2 ∂μ):
    0≤londonFourierCoulomb μ coord F ∧
    londonFourierCoulomb μ coord F≤(2*Real.pi)*(∑k,∫ x,(F x k)^2 ∂μ):=by
  let A:=fun ξ=>londonLongitudinalSq (coord ξ) (londonFourierComponent μ coord F ξ)
  let B:=fun ξ=>londonComplexSq (londonFourierComponent μ coord F ξ)
  have hA:∀ξ,0≤A ξ ∧ A ξ≤B ξ:=fun ξ=>actual_london_longitudinal_le _ _
  have hBI:Integrable B μ:=integrable_finset_sum _ (fun k _=>hInt k)
  have hAI:Integrable A μ:=hBI.mono' hMeas (Filter.Eventually.of_forall (fun ξ=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hA ξ).1];exact (hA ξ).2))
  have hI:∫ ξ,A ξ ∂μ≤∫ ξ,B ξ ∂μ:=integral_mono hAI hBI (fun ξ=>(hA ξ).2)
  have hBE:(∫ ξ,B ξ ∂μ)=∑k,∫ x,(F x k)^2 ∂μ:=by
    unfold B londonComplexSq
    rw [integral_finset_sum _ (fun k _=>hInt k)]
    simp_rw [hPlan]
  unfold londonFourierCoulomb
  refine ⟨mul_nonneg (by positivity) (integral_nonneg (fun ξ=>(hA ξ).1)),?_⟩
  exact mul_le_mul_of_nonneg_left (hI.trans_eq hBE) (by positivity)

#print axioms actual_london_longitudinal_le
#print axioms actual_london_fourier_coulomb_bound
end
end LondonLower
