import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Actual longitudinal integrals for the mixed-boundary Steklov strip.
Index n=0 here denotes the first positive Dirichlet frequency (n+1)π/L,
not the genuine zero-frequency Neumann mode. -/
noncomputable section
open MeasureTheory Set
open scoped Interval

namespace SharpSteklov

def longfreq (L : ℝ) (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ) * Real.pi / L

theorem longfreq_positive {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < longfreq L n := by
  unfold longfreq
  exact div_pos (mul_pos (by exact_mod_cast Nat.zero_lt_succ n) Real.pi_pos) hL

theorem longfreq_injective {L : ℝ} (hL : 0 < L) : Function.Injective (longfreq L) := by
  intro i j h
  have e := congrArg (fun x : ℝ => x * L) h
  simp only [longfreq, div_mul_cancel₀ _ hL.ne'] at e
  have en : ((i+1 : ℕ) : ℝ) = ((j+1 : ℕ) : ℝ) := mul_right_cancel₀ Real.pi_ne_zero e
  have hn : i+1 = j+1 := by exact_mod_cast en
  omega

theorem sin_longfreq_right {L : ℝ} (hL : 0 < L) (n : ℕ) :
    Real.sin (longfreq L n * L) = 0 := by
  rw [longfreq, div_mul_cancel₀ _ hL.ne']
  exact Real.sin_nat_mul_pi (n+1)

theorem continuous_freq_cos (s : ℝ) : Continuous (fun x : ℝ => Real.cos (s*x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

theorem continuous_freq_sin (s : ℝ) : Continuous (fun x : ℝ => Real.sin (s*x)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

theorem hasDerivAt_freq_sin (s x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (s*y)) (s*Real.cos (s*x)) x := by
  have hl : HasDerivAt (fun y : ℝ => s*y) s x := by
    simpa using (hasDerivAt_id x).const_mul s
  simpa only [Function.comp_def,mul_comm] using (Real.hasDerivAt_sin (s*x)).comp x hl

private theorem integral_freq_cos_eq_zero {L s : ℝ}
    (hs : s ≠ 0) (hEnd : Real.sin (s*L) = 0) :
    (∫ x in 0..L, Real.cos (s*x)) = 0 := by
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => Real.sin (s*y)/s) (Real.cos (s*x)) x := by
    have hd' := (hasDerivAt_freq_sin s x).div_const s
    have e : s*Real.cos (s*x)/s = Real.cos (s*x) := by field_simp
    simpa only [e] using hd'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_freq_cos s).intervalIntegrable 0 L)]
  simp [hEnd]

private theorem integral_freq_cos_plus {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    (∫ x in 0..L, Real.cos ((longfreq L i + longfreq L j)*x)) = 0 := by
  apply integral_freq_cos_eq_zero (add_pos (longfreq_positive hL i) (longfreq_positive hL j)).ne'
  rw [add_mul,Real.sin_add,sin_longfreq_right hL i,sin_longfreq_right hL j]
  ring

private theorem integral_freq_cos_diff {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    (∫ x in 0..L, Real.cos ((longfreq L i - longfreq L j)*x)) = if i=j then L else 0 := by
  by_cases hij : i = j
  · subst j
    simp [intervalIntegral.integral_const]
  · rw [if_neg hij]
    have hs : longfreq L i - longfreq L j ≠ 0 := sub_ne_zero.mpr fun h =>
      hij (longfreq_injective hL h)
    apply integral_freq_cos_eq_zero hs
    rw [sub_mul,Real.sin_sub,sin_longfreq_right hL i,sin_longfreq_right hL j]
    ring

theorem integral_longfreq_sin_gram {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    (∫ x in 0..L, Real.sin (longfreq L i*x) * Real.sin (longfreq L j*x)) =
      if i=j then L/2 else 0 := by
  have h :
      2 * (∫ x in 0..L, Real.sin (longfreq L i*x)*Real.sin (longfreq L j*x)) =
        (if i=j then L else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ x in 0..L, Real.cos ((longfreq L i-longfreq L j)*x) -
          Real.cos ((longfreq L i+longfreq L j)*x) := by
            apply intervalIntegral.integral_congr
            intro x _
            dsimp only
            rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
            ring
      _ = _ := by
        rw [intervalIntegral.integral_sub
            ((continuous_freq_cos (longfreq L i-longfreq L j)).intervalIntegrable 0 L)
            ((continuous_freq_cos (longfreq L i+longfreq L j)).intervalIntegrable 0 L),
          integral_freq_cos_diff hL i j, integral_freq_cos_plus hL i j, sub_zero]
  by_cases hij : i = j <;> simp only [hij, if_true, if_false] at h ⊢ <;> linarith

theorem integral_longfreq_cos_gram {L : ℝ} (hL : 0 < L) (i j : ℕ) :
    (∫ x in 0..L, Real.cos (longfreq L i*x) * Real.cos (longfreq L j*x)) =
      if i=j then L/2 else 0 := by
  have h :
      2 * (∫ x in 0..L, Real.cos (longfreq L i*x)*Real.cos (longfreq L j*x)) =
        (if i=j then L else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ x in 0..L, Real.cos ((longfreq L i-longfreq L j)*x) +
          Real.cos ((longfreq L i+longfreq L j)*x) := by
            apply intervalIntegral.integral_congr
            intro x _
            dsimp only
            rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
            ring
      _ = _ := by
        rw [intervalIntegral.integral_add
            ((continuous_freq_cos (longfreq L i-longfreq L j)).intervalIntegrable 0 L)
            ((continuous_freq_cos (longfreq L i+longfreq L j)).intervalIntegrable 0 L),
          integral_freq_cos_diff hL i j, integral_freq_cos_plus hL i j, add_zero]
  by_cases hij : i = j <;> simp only [hij, if_true, if_false] at h ⊢ <;> linarith

end SharpSteklov
