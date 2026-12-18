import ActualSlopeTail
import Mathlib.Analysis.Calculus.Deriv.Slope

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

theorem posB_zero : posB 0 = 2 := by norm_num [posB,posA_zero]

theorem posB_gt_two : ∀ᶠ q in 𝓝[>] (0:ℝ), 2<posB q := by
  have HD : HasDerivAt posB (1/3:ℝ) 0 := by
    rw [← posB_first]
    exact (posB_germ.differentiableAt (by norm_num)).hasDerivAt
  have hS := (hasDerivAt_iff_tendsto_slope_left_right.mp HD).2.eventually_const_lt
    (by norm_num : (0:ℝ)<1/3)
  have hP : ∀ᶠ q in 𝓝[>] (0:ℝ), q∈Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hP,hS] with q hq h
  rw [slope_def_field,posB_zero,sub_zero] at h
  exact sub_pos.mp ((div_pos_iff.mp h).resolve_right (fun hn => (not_lt_of_ge hq.le) hn.2) |>.1)

theorem TricomiProfile.above_line_atTop {H : ℝ → ℝ} (E : TricomiProfile H) :
    ∀ᶠ r in atTop, 2*r < reciprocalSlope H r := by
  have HT : Tendsto qarg atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨qarg_tendsto,(eventually_gt_atTop (0:ℝ)).mono (fun r hr => qarg_pos hr)⟩
  filter_upwards [HT.eventually posB_gt_two,eventually_gt_atTop (0:ℝ)] with r h hr
  rw [E.pos_slope hr,posG]
  nlinarith only [mul_pos hr (sub_pos.mpr h)]

theorem TricomiProfile.left_value_zero {H : ℝ → ℝ} (E : TricomiProfile H) :
    Tendsto (fun r => reciprocalSlope H (-r)) atTop (𝓝 0) := by
  have hp : Tendsto (fun r : ℝ => (9/2:ℝ)/r^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))).const_mul (9/2:ℝ)
  have hB := negB_germ.continuousAt.tendsto.comp qarg_tendsto
  have HH : Tendsto (negG negB) atTop (𝓝 0) := by simpa [negG] using hp.mul hB
  apply HH.congr'
  exact (eventually_gt_atTop (0:ℝ)).mono (fun _ hr => (E.neg_slope hr).symm)

theorem TricomiProfile.right_perspective_zero {H : ℝ → ℝ} (E : TricomiProfile H) :
    Tendsto (fun r => reciprocalSlope H r - r*deriv (reciprocalSlope H) r) atTop (𝓝 0) := by
  have hA : Tendsto (fun r : ℝ => (9/2:ℝ)/r^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))).const_mul (9/2:ℝ)
  have hD : Tendsto (fun r => deriv posB (qarg r)) atTop (𝓝 (deriv posB 0)) :=
    (germ_deriv posB_germ (by norm_num : (0:WithTop ℕ∞)+1≤∞)).continuousAt.tendsto.comp qarg_tendsto
  have hT : Tendsto (fun r : ℝ => 3*((9/2:ℝ)/r^2)*deriv posB (qarg r)) atTop (𝓝 0) := by
    simpa using (hA.const_mul 3).mul hD
  apply hT.congr'
  have hD' := ((posB_germ.of_le (by norm_num : (1:WithTop ℕ∞)≤∞)).eventually (by norm_num))
  filter_upwards [qarg_tendsto.eventually hD',eventually_gt_atTop (0:ℝ)] with r hD hr
  have hE : reciprocalSlope H =ᶠ[𝓝 r] posG posB := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using E.pos_slope hx
  rw [E.pos_slope hr,hE.deriv_eq,(posG_deriv hr.ne' (hD.differentiableAt (by decide))).deriv]
  unfold posG qarg
  field_simp
  <;> ring

#print axioms TricomiProfile.above_line_atTop
#print axioms TricomiProfile.right_perspective_zero
end XuSchwarz
