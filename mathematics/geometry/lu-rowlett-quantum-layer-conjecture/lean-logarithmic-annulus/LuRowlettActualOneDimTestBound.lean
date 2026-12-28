import LuRowlettActualWeightedTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential

/-- The one-dimensional fundamental theorem step in the compact-support
two-dimensional L4 Sobolev estimate. -/
theorem lineSquareBound (g d:ℝ→ℝ) (hg:∀ x,HasDerivAt g (d x) x)
    (hI:Integrable (fun x=>g x*d x) volume) (c:ℝ) (hc:∀ x≤c,g x=0) (x:ℝ) :
    (g x)^2≤2*∫ y,|g y*d y| := by
  by_cases hx:x≤c
  · rw [hc x hx,zero_pow (by norm_num)]
    exact mul_nonneg (by norm_num) (integral_nonneg (fun _=>abs_nonneg _))
  · have hcx:c≤x:=le_of_not_ge hx
    have hd:∀ y∈uIcc c x,HasDerivAt (fun t=>g t^2) (2*(g y*d y)) y:=by
      intro y hy
      have h:=(hg y).pow 2
      convert h using 1 <;> ring
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hI.const_mul 2).intervalIntegrable
    rw [hc c le_rfl,zero_pow (by norm_num),sub_zero,intervalIntegral.integral_const_mul] at hFTC
    rw [←hFTC]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤|∫ y in c..x,g y*d y|:=le_abs_self _
      _≤∫ y in c..x,|g y*d y|:=intervalIntegral.abs_integral_le_integral_abs hcx
      _≤_:=by
        rw [intervalIntegral.integral_of_le hcx]
        exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun _=>abs_nonneg _)) hI.abs

#print axioms lineSquareBound
end LuRowlettLogPotential
