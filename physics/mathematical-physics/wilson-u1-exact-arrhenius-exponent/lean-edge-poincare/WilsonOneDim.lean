import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace WilsonUpper
open Set MeasureTheory intervalIntegral

theorem interval_square_cs (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, f t)^2 ≤ x*(∫ t in (0:ℝ)..x, (f t)^2) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  let I := ∫ t in (0:ℝ)..x, f t
  let m := I/x
  have H : 0 ≤ ∫ t in (0:ℝ)..x, (f t-m)^2 :=
    intervalIntegral.integral_nonneg h.le (fun _ _ => sq_nonneg _)
  have e (t : ℝ) : (f t-m)^2 = (f t)^2-2*m*f t+m^2 := by ring
  simp_rw [e] at H
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at H
  · change 0 ≤ (∫ t in (0:ℝ)..x, (f t)^2) - 2*m*I+x*m^2 at H
    have hm : x*m = I := by dsimp [m]; field_simp
    have H' := mul_nonneg h.le H
    nlinarith only [H',congrArg (fun z : ℝ => z^2) hm, congrArg (fun z : ℝ => I*z) hm]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem anchored_weighted_half (f df w : ℝ → ℝ) (hdf : Continuous df) (hw : Continuous w)
    (hF : ∀ t, HasDerivAt f (df t) t) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ t, 0 ≤ w t) (hm : AntitoneOn w (Icc 0 B)) :
    (∫ t in (0:ℝ)..B, w t*(f t-f 0)^2) ≤
      (B^2/2)*(∫ t in (0:ℝ)..B, w t*(df t)^2) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  let J := ∫ t in (0:ℝ)..B, w t*(df t)^2
  have h (x : ℝ) (hx : x ∈ Icc 0 B) : w x*(f x-f 0)^2 ≤ x*J := by
    have H := interval_square_cs df hdf x hx.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (hdf.intervalIntegrable _ _)] at H
    have hwx : 0 ≤ w x := hW x
    have hJ : (∫ t in (0:ℝ)..x, w x*(df t)^2) ≤ J := by
      calc
        _ ≤ ∫ t in (0:ℝ)..x, w t*(df t)^2 := by
          apply intervalIntegral.integral_mono_on hx.1
          · apply Continuous.intervalIntegrable; fun_prop
          · apply Continuous.intervalIntegrable; fun_prop
          · intro t ht
            exact mul_le_mul_of_nonneg_right (hm ⟨ht.1,ht.2.trans hx.2⟩ hx ht.2) (sq_nonneg _)
        _ ≤ J := by
          apply intervalIntegral.integral_mono_interval (μ := volume) le_rfl hx.1 hx.2
          · filter_upwards with t
            exact mul_nonneg (hW t) (sq_nonneg _)
          · apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_const_mul] at hJ
    exact (mul_le_mul_of_nonneg_left H hwx).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hJ hx.1)
  calc
    _ ≤ ∫ t in (0:ℝ)..B, t*J := by
      apply intervalIntegral.integral_mono_on hB
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
      · exact h
    _ = _ := by
      rw [intervalIntegral.integral_mul_const,integral_id]
      simp [J]
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory intervalIntegral

def vonMisesWeight (β θ : ℝ) : ℝ := Real.exp (β*Real.cos θ)

theorem vonMises_anchor (β : ℝ) (hβ : 0 ≤ β) (f df : ℝ → ℝ) (hdf : Continuous df)
    (hF : ∀ t, HasDerivAt f (df t) t) :
    (∫ t in (-Real.pi)..Real.pi, vonMisesWeight β t*(f t-f 0)^2) ≤
      (Real.pi^2/2)*(∫ t in (-Real.pi)..Real.pi, vonMisesWeight β t*(df t)^2) := by
  have hW : Continuous (vonMisesWeight β) := by unfold vonMisesWeight; fun_prop
  have hpos (t : ℝ) : 0 ≤ vonMisesWeight β t := (Real.exp_pos _).le
  have hmono : AntitoneOn (vonMisesWeight β) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.antitoneOn_cos hx hy hxy) hβ)
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  have Hplus := anchored_weighted_half f df (vonMisesWeight β) hdf hW hF _ Real.pi_pos.le hpos hmono
  have hr : ∀ t : ℝ, HasDerivAt (fun s => f (-s)) (-df (-t)) t := by
    intro t
    simpa only [mul_neg, mul_one] using (hF (-t)).comp t ((hasDerivAt_id t).neg)
  have Hminus := anchored_weighted_half (fun t => f (-t)) (fun t => -df (-t)) (vonMisesWeight β)
    (by fun_prop) hW hr _ Real.pi_pos.le hpos hmono
  have hwne (t : ℝ) : vonMisesWeight β (-t) = vonMisesWeight β t := by simp [vonMisesWeight]
  have hL : (∫ t in (-Real.pi)..0, vonMisesWeight β t*(f t-f 0)^2) =
      ∫ t in (0:ℝ)..Real.pi, vonMisesWeight β t*(f (-t)-f 0)^2 := by
    rw [← neg_zero,← intervalIntegral.integral_comp_neg]
    simp [hwne]
  have hR : (∫ t in (-Real.pi)..0, vonMisesWeight β t*(df t)^2) =
      ∫ t in (0:ℝ)..Real.pi, vonMisesWeight β t*(df (-t))^2 := by
    rw [← neg_zero,← intervalIntegral.integral_comp_neg]
    simp [hwne]
  simp only [neg_zero,neg_sq] at Hminus
  rw [← hL,← hR] at Hminus
  have cs : ∀ (g : ℝ → ℝ), Continuous g →
      (∫ t in (-Real.pi)..Real.pi, g t) =
      (∫ t in (-Real.pi)..0, g t) + (∫ t in (0:ℝ)..Real.pi, g t) := by
    intro g hg
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  rw [cs _ (by fun_prop),cs _ (by fun_prop)]
  nlinarith only [Hplus,Hminus]

#print axioms vonMises_anchor
end WilsonUpper
end
