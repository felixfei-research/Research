import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
namespace XuLargeN
noncomputable def innovationKernel (u : ℝ) : ℝ :=
  Real.exp (-u / 2) - Real.exp (-(3*u) / 2)

noncomputable def innovationVariance (δ : ℝ) : ℝ :=
  ∫ u in 0..δ, innovationKernel u ^ 2

theorem innovationKernel_lower {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.exp (-(3:ℝ)/2) * u ≤ innovationKernel u := by
  have e₁ : Real.exp (-(3:ℝ)/2) ≤ Real.exp (-(3*u)/2) :=
    Real.exp_le_exp.mpr (by linarith [hu.2])
  have e₂ : 1 + u ≤ Real.exp u := by simpa [add_comm] using Real.add_one_le_exp u
  have he : innovationKernel u = Real.exp (-(3*u)/2) * (Real.exp u - 1) := by
    unfold innovationKernel
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact mul_le_mul e₁ (by linarith) hu.1 (Real.exp_nonneg _)

theorem innovationVariance_lower {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Real.exp (-3) * δ^3 / 3 ≤ innovationVariance δ := by
  have hcont : Continuous innovationKernel := by unfold innovationKernel; fun_prop
  have hpoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) δ) :
      Real.exp (-3) * u^2 ≤ innovationKernel u ^ 2 := by
    have h := innovationKernel_lower ⟨hu.1, hu.2.trans hδ.2⟩
    have he : Real.exp (-(3 : ℝ)/2)^2 = Real.exp (-3) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← he, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hu.1) h 2
  have hcomp : (∫ u in 0..δ, Real.exp (-3) * u^2) ≤ ∫ u in 0..δ, innovationKernel u ^ 2 :=
    intervalIntegral.integral_mono_on (μ := volume) hδ.1
    (by exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 δ)
    ((hcont.pow 2).intervalIntegrable 0 δ) hpoint
  unfold innovationVariance
  calc
    _ = ∫ u in 0..δ, Real.exp (-3) * u^2 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    _ ≤ _ := hcomp
end XuLargeN
