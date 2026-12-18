import WassersteinLocalBumps
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology ContDiff
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

def localBump (c r : ℝ) (hr : 0<r) : ContDiffBump c :=
  ⟨r/4,r/2,by positivity,by linarith⟩

theorem bump_one_center (c r : ℝ) (hr : 0<r) : localBump c r hr c=1 :=
  (localBump c r hr).one_of_mem_closedBall (Metric.mem_closedBall_self (localBump c r hr).rIn_pos.le)

theorem bump_zero_outside (c r : ℝ) (hr : 0<r) {x : ℝ} (hx : x ∉ Ioo (c-r) (c+r)) :
    localBump c r hr x=0 := by
  have hc : x ∉ Metric.ball c (r/2) := fun h => hx (by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩)
  by_contra hn
  apply hc
  have h : x ∈ Function.support (localBump c r hr) := hn
  rw [ContDiffBump.support_eq] at h
  exact h

theorem bump_deriv_zero_outside (c r : ℝ) (hr : 0<r) {x : ℝ} (hx : x ∉ Ioo (c-r) (c+r)) :
    deriv (localBump c r hr : ℝ→ℝ) x=0 := by
  by_contra hn
  have h := support_deriv_subset (show x ∈ Function.support (deriv (localBump c r hr : ℝ→ℝ)) from hn)
  rw [ContDiffBump.tsupport_eq] at h
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at h
  change -(r/2) ≤ x-c ∧ x-c ≤ r/2 at h
  exact hx ⟨by linarith [h.1],by linarith [h.2]⟩

theorem bump_continuousDeriv {c : ℝ} (f : ContDiffBump c) : Continuous (deriv f) :=
  (f.contDiff : ContDiff ℝ 1 f).continuous_deriv (by decide)

theorem bump_lipschitz {c : ℝ} (f : ContDiffBump c) : ∃ L : ℝ≥0, LipschitzWith L f := by
  have hcs : HasCompactSupport (deriv (f : ℝ→ℝ)) := f.hasCompactSupport.deriv
  obtain ⟨C,hC⟩ := (bump_continuousDeriv f).bounded_above_of_compact_support hcs
  let L : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  refine ⟨L,?_⟩
  have H : LipschitzOnWith L f univ := convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (((f.contDiff : ContDiff ℝ 1 f).differentiable le_rfl x).hasDerivAt).hasDerivWithinAt)
    (fun x _ => NNReal.coe_le_coe.mp ((hC x).trans (le_max_left _ _)))
  exact lipschitzOnWith_univ.mp H

end HermiteGap
