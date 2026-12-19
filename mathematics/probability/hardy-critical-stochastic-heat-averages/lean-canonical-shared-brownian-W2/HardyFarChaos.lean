import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open Set MeasureTheory
namespace HardyShortTime

theorem exp_remainder_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  linarith [Real.add_one_le_exp x]

/-- Deterministic Taylor estimate needed on the no-hit event.
    The constant uses the maximum pre-hit integrated potential. -/
theorem exp_remainder_le_of_le_one {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 - x ≤ x ^ 2 := by
  have h := Real.exp_bound' hx h1 (n := 2) (by decide)
  norm_num [Finset.sum_range_succ] at h
  nlinarith [sq_nonneg x]

theorem exp_remainder_le_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ Real.exp x := by linarith

/-- Exact splitting of the higher-chaos expectation with the lower-order
    contribution removed before splitting. -/
theorem far_higher_chaos_of_stopped_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hit : Set Ω)
    (hhit : MeasurableSet hit) (hA : Integrable A μ)
    (hE : Integrable (fun ω => Real.exp (A ω)) μ)
    {b e : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA0 : ∀ ω, 0 ≤ A ω) (hno : ∀ ω ∉ hit, A ω ≤ b)
    (hbad : (∫ ω in hit, Real.exp (A ω) ∂μ) ≤ e) :
    0 ≤ (∫ ω, Real.exp (A ω) ∂μ) - 1 - (∫ ω, A ω ∂μ) ∧
    (∫ ω, Real.exp (A ω) ∂μ) - 1 - (∫ ω, A ω ∂μ) ≤ b ^ 2 + e := by
  let F : Ω → ℝ := fun ω => Real.exp (A ω) - 1 - A ω
  have hi : Integrable F μ := (hE.sub (integrable_const 1)).sub hA
  have hv : (∫ ω, F ω ∂μ) = (∫ ω, Real.exp (A ω) ∂μ) - 1 - (∫ ω, A ω ∂μ) := by
    have hi1 : Integrable (fun ω => Real.exp (A ω) - (1 : ℝ)) μ :=
      hE.sub (integrable_const 1)
    calc
      _ = (∫ ω, Real.exp (A ω) - (1 : ℝ) ∂μ) - (∫ ω, A ω ∂μ) := integral_sub hi1 hA
      _ = _ := by
        have h := integral_sub hE (integrable_const (μ := μ) (1 : ℝ))
        simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul] at h
        exact congrArg (· - (∫ ω, A ω ∂μ)) h
  rw [← hv]
  refine ⟨integral_nonneg (fun ω => exp_remainder_nonneg _), ?_⟩
  rw [← integral_add_compl hhit hi]
  have hb : (∫ ω in hit, F ω ∂μ) ≤ e :=
    (setIntegral_mono_on hi.integrableOn hE.integrableOn hhit
      (fun ω _ => exp_remainder_le_exp (hA0 ω))).trans hbad
  have hn : (∫ ω in hitᶜ, F ω ∂μ) ≤ b ^ 2 := by
    calc
      _ ≤ ∫ _ω in hitᶜ, b ^ 2 ∂μ :=
        setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn hhit.compl (fun ω hω =>
          (exp_remainder_le_of_le_one (hA0 ω) ((hno ω hω).trans hb1)).trans
            (sq_le_sq' (by linarith [hA0 ω]) (hno ω hω)))
      _ ≤ b ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (measureReal_le_one)

  linarith

end HardyShortTime
