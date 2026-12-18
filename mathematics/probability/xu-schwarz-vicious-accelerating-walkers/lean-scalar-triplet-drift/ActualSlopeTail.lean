import TricomiProfiles
import SlopeGermCurvature
import Mathlib.Analysis.Calculus.Deriv.Shift

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def reciprocalSlope (H : ℝ → ℝ) (x : ℝ) := H x / deriv H x

structure TricomiProfile (H : ℝ → ℝ) : Prop where
  branches : ∃ (p n : ℝ), 0<p ∧ 0<n ∧
    (∀ r>0, H r = p*posH r) ∧ (∀ r>0, H (-r) = n*negHRadius r)

private theorem cp_positive : 0<cp := by unfold cp; positivity
private theorem cn_positive : 0<cn := by unfold cn; positivity

theorem TricomiProfile.pos_slope {H : ℝ → ℝ} (E : TricomiProfile H) {r : ℝ} (hr : 0<r) :
    reciprocalSlope H r = posG posB r := by
  obtain ⟨p,n,hp,_,hH,_⟩ := E.branches
  have HD : HasDerivAt H _ r := ((hasDerivAt_posH hr).const_mul p).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with x hx using hH x hx)
  have hpow : r^(1/2:ℝ) = r^(-1/2:ℝ)*r := by
    calc
      _ = r^(-1/2+1:ℝ) := by congr 1 <;> norm_num
      _ = _ := by rw [rpow_add hr,rpow_one]
  let D := posA (qarg r) / 2 - 3 * qarg r * deriv posA (qarg r)
  unfold reciprocalSlope posG posB
  rw [HD.deriv,hH r hr,posH_profile hr,hpow]
  by_cases hz : D = 0
  · simp only [D] at hz
    rw [hz,mul_zero,mul_zero,div_zero,div_zero,mul_zero]
  · field_simp [hz, hp.ne',cp_positive.ne',(rpow_pos_of_pos hr (-1/2:ℝ)).ne']
    <;> ring

theorem TricomiProfile.neg_slope {H : ℝ → ℝ} (E : TricomiProfile H) {r : ℝ} (hr : 0<r) :
    reciprocalSlope H (-r) = negG negB r := by
  obtain ⟨p,n,_,hn,_,hH⟩ := E.branches
  have HD : HasDerivAt (fun x => H (-x)) _ r := ((hasDerivAt_negHRadius hr).const_mul n).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with x hx using hH x hx)
  have he := HD.deriv
  rw [deriv_comp_neg] at he
  have he' := congrArg Neg.neg he
  simp only [neg_neg,mul_neg] at he'
  let D := (3+5/2*qarg r)*negA (qarg r)+3*(qarg r)^2*deriv negA (qarg r)
  unfold reciprocalSlope negG negB
  rw [he',hH r hr,negH_profile hr]
  by_cases hz : D = 0
  · simp only [D] at hz
    rw [hz,mul_zero,mul_zero,div_zero,div_zero,mul_zero]
  · have hx : qarg r ≠ 0 := (qarg_pos hr).ne'
    field_simp [hz, hn.ne',cn_positive.ne',(rpow_pos_of_pos hr (-5/2:ℝ)).ne',(exp_pos _).ne',hr.ne',hx]
    unfold qarg
    field_simp
    <;> ring

theorem TricomiProfile.right_tail_curvature {H : ℝ → ℝ} (E : TricomiProfile H) :
    ∀ᶠ r in atTop, 0 < deriv (deriv (reciprocalSlope H)) r := by
  filter_upwards [posG_eventually_curvature,eventually_gt_atTop (0:ℝ)] with r hh hr
  have HE : reciprocalSlope H =ᶠ[𝓝 r] posG posB := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using E.pos_slope hx
  rw [HE.deriv.deriv_eq]; exact hh

theorem TricomiProfile.left_tail_curvature {H : ℝ → ℝ} (E : TricomiProfile H) :
    ∀ᶠ r in atTop, 0 < deriv (deriv (reciprocalSlope H)) (-r) := by
  filter_upwards [negG_eventually_curvature,eventually_gt_atTop (0:ℝ)] with r hh hr
  have HE : (fun x => reciprocalSlope H (-x)) =ᶠ[𝓝 r] negG negB := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using E.neg_slope hx
  have he := HE.deriv.deriv_eq
  have he' : deriv (fun x => deriv (fun y => reciprocalSlope H (-y)) x) r =
      deriv (deriv (negG negB)) r := he
  simp only [deriv_comp_neg,deriv.fun_neg,neg_neg] at he'
  rwa [he']

#print axioms TricomiProfile.right_tail_curvature
#print axioms TricomiProfile.left_tail_curvature
end XuSchwarz
