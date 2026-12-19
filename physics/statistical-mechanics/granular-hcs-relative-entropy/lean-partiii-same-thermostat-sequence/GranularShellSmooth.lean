import GranularConstantMain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
open Set Filter Metric MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def smoothRadiusSq (v : Vel) : ℝ :=
  ‖v‖^2 + Real.smoothTransition (1 - 8*‖v‖^2)/4

noncomputable def smoothRadius (v : Vel) : ℝ := Real.sqrt (smoothRadiusSq v)

lemma smoothRadiusSq_pos (v : Vel) : 0<smoothRadiusSq v := by
  unfold smoothRadiusSq
  by_cases h : v=0
  · simp [h]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
      (div_nonneg (Real.smoothTransition.nonneg _) (by norm_num))

lemma smoothRadius_contDiff {n : ℕ∞} : ContDiff ℝ n smoothRadius := by
  have hsq : ContDiff ℝ n (fun v : Vel=>‖v‖^2) := contDiff_norm_sq ℝ
  have hi : ContDiff ℝ n (fun v : Vel=>1-8*‖v‖^2) :=
    contDiff_const.sub (contDiff_const.mul hsq)
  have hc : ContDiff ℝ n smoothRadiusSq := hsq.add
    ((Real.smoothTransition.contDiff.comp hi).div_const 4)
  exact hc.sqrt (fun v=>(smoothRadiusSq_pos v).ne')

lemma smoothRadius_eq {v : Vel} (hv : 1/2≤‖v‖) : smoothRadius v=‖v‖ := by
  unfold smoothRadius smoothRadiusSq
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg (‖v‖-1/2)]),zero_div,add_zero,
      Real.sqrt_sq (norm_nonneg _)]

lemma smoothRadius_lt_one {v : Vel} (hv : ‖v‖<1/2) : smoothRadius v<1 := by
  apply (Real.sqrt_lt' (show 0<(1:ℝ) by norm_num)).2
  unfold smoothRadiusSq
  have hb : ‖v‖^2≤1/4 := by
    nlinarith [mul_nonneg (norm_nonneg v) (show 0≤1/2-‖v‖ by linarith)]
  linarith [Real.smoothTransition.le_one (1-8*‖v‖^2)]

noncomputable def rawRadialShell (φ : ℝ→ℝ) (R : ℝ) (v : Vel) : ℝ := φ (‖v‖-R)

lemma raw_shell_scaled (φ : ℝ→ℝ) (hφ : ∀ x≤0,φ x=0)
    {R : ℝ} (hR : 1≤R) (v : Vel) :
    rawRadialShell φ R v=φ (R*smoothRadius (R⁻¹•v)-R) := by
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hnorm : ‖R⁻¹•v‖=R⁻¹*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR0)]
  have hrecover : R*‖R⁻¹•v‖=‖v‖ := by rw [hnorm,←mul_assoc,mul_inv_cancel₀ hR0.ne',one_mul]
  unfold rawRadialShell
  by_cases h : 1/2≤‖R⁻¹•v‖
  · rw [smoothRadius_eq h,hrecover]
  · push_neg at h
    have h₁ : ‖v‖-R≤0 := by rw [←hrecover]; nlinarith
    have h₂ := smoothRadius_lt_one h
    rw [hφ _ h₁,hφ _ (by nlinarith)]

lemma raw_shell_smooth (φ : ℝ→ℝ) (hφ : ContDiff ℝ (↑(⊤:ℕ∞)) φ)
    (hs : ∀ x≤0,φ x=0) {R : ℝ} (hR : 1≤R) : ContDiff ℝ (↑(⊤:ℕ∞)) (rawRadialShell φ R) := by
  have h : rawRadialShell φ R=fun v=>φ (R*smoothRadius (R⁻¹•v)-R) := funext (raw_shell_scaled φ hs hR)
  rw [h]
  exact hφ.comp ((contDiff_const.mul (smoothRadius_contDiff.comp
    (contDiff_const.smul contDiff_id))).sub contDiff_const)
end GranularLocal
