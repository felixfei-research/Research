import ASEPActualVerticalOrbitRowSupport
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Complex.Exponential
open Finset BigOperators ENNReal MeasureTheory
namespace ASEPTwoPin
noncomputable section

/-- Actual inverse Fourier coefficient on a finite-frequency band, with the band measure
    already normalized. The representation, not a global Fourier unitary, is explicit. -/
def bandCoefficient (μ:Measure ℝ) (a:ℝ→ℂ) (k:ℤ) : ℂ :=
  ∫ t, a t*Complex.exp ((↑((k:ℝ)*t):ℂ)*Complex.I) ∂μ

theorem bandCoefficient_sq (μ:Measure ℝ) [IsFiniteMeasure μ] (a:ℝ→ℂ) (ha:MemLp a 2 μ) (k:ℤ) :
    ‖bandCoefficient μ a k‖^2≤μ.real Set.univ*(∫ t,‖a t‖^2 ∂μ) := by
  have h:=norm_integral_le_integral_norm (μ:=μ) (fun t=>a t*Complex.exp ((↑((k:ℝ)*t):ℂ)*Complex.I))
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one] at h
  have h2 : Real.HolderConjugate (2:ℝ) 2 := by norm_num [Real.holderConjugate_iff]
  have hha : MemLp (fun t=>‖a t‖) (ENNReal.ofReal 2) μ:=by simpa using ha.norm
  have hb : MemLp (fun _ :ℝ => (1:ℝ)) (ENNReal.ofReal 2) μ:=memLp_const 1
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) h2 (Filter.Eventually.of_forall fun t=>norm_nonneg (a t)) (Filter.Eventually.of_forall fun _=>zero_le_one) hha hb
  simp only [mul_one,integral_const,smul_eq_mul] at hh
  norm_num at hh
  rw [←Real.sqrt_eq_rpow, ←Real.sqrt_eq_rpow] at hh
  have hn : 0≤∫ t,‖a t‖^2 ∂μ:=integral_nonneg fun t=>sq_nonneg _
  have hm : 0≤μ.real Set.univ:=ENNReal.toReal_nonneg
  have hc : ‖bandCoefficient μ a k‖ ≤ √(∫ t,‖a t‖^2 ∂μ)*√(μ.real Set.univ):=h.trans hh
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hc
  rw [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hm,mul_comm] at hs
  exact hs

theorem actualBandRowHitMass (B:Finset Site) (D:Finset ℤ) (μ:Measure ℝ) [IsFiniteMeasure μ]
    (a:ℝ→ℂ) (ha:MemLp a 2 μ) :
    ∑ k∈rowHitShifts B D, ‖bandCoefficient μ a k‖^2 ≤
      (B.card:ℝ)*(D.card:ℝ)*μ.real Set.univ*(∫ t,‖a t‖^2 ∂μ) := by
  calc
    _ ≤ ∑ _k∈rowHitShifts B D, μ.real Set.univ*(∫ t,‖a t‖^2 ∂μ):=
      Finset.sum_le_sum fun k _=>bandCoefficient_sq μ a ha k
    _ = ((rowHitShifts B D).card:ℝ)*(μ.real Set.univ*(∫ t,‖a t‖^2 ∂μ)):=by simp
    _ ≤ _ := by
      have h : ((rowHitShifts B D).card:ℝ)≤(B.card:ℝ)*(D.card:ℝ):=by exact_mod_cast rowHitShifts_card B D
      calc
        _ ≤ ((B.card:ℝ)*(D.card:ℝ))*(μ.real Set.univ*(∫ t,‖a t‖^2 ∂μ)) := mul_le_mul_of_nonneg_right h (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun t=>sq_nonneg _))
        _ = _ := by ring

#print axioms bandCoefficient_sq
#print axioms actualBandRowHitMass
end
end ASEPTwoPin
