import RobinCapsuleSmoothRegular
import RobinCapsuleStrictReversal
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RobinFull
open RobinCapsule RobinInterval
set_option maxHeartbeats 1300000
theorem smooth_strictly_convex_capsule_interval_reversal (d:ℕ) {D β:ℝ} (hD:0<D) (hβ:0<β):
    ∃ K:CenteredRegion (d+2),diam K.region.carrier=D ∧
      (∃ F:Point (d+2)→ℝ,K.region.carrier={z | F z<1} ∧ ContDiff ℝ ⊤ F ∧
        StrictConvex ℝ {z | F z≤1} ∧ (∀ z,F z=1→fderiv ℝ F z≠0)) ∧
      robinEigenvalue K β 1-robinEigenvalue K β 0<
        robinEigenvalue (capIntervalBody (D/2) (by positivity)) β 1-
        robinEigenvalue (capIntervalBody (D/2) (by positivity)) β 0 := by
  obtain ⟨ε,hε,he,hg⟩:=actual_capsule_strict_interval_reversal d hD hβ
  have H:= (cap_smooth_scaled_spectrum d hε he hβ.le 1).sub (cap_smooth_scaled_spectrum d hε he hβ.le 0)
  obtain ⟨n,hn⟩:=(H.eventually_lt_const hg).exists
  have Hr:=cap_interval_physical_roots (a:=D/2) (by positivity) hβ
  rw [show 2*(D/2)=D by ring] at Hr
  refine ⟨capSmoothScale d D ε hε he n,cap_smooth_exact_diameter d hε he n,⟨_,cap_smooth_regular d hε he n⟩,?_⟩
  rw [Hr.1,Hr.2]
  exact hn
#print axioms smooth_strictly_convex_capsule_interval_reversal
end RobinFull
