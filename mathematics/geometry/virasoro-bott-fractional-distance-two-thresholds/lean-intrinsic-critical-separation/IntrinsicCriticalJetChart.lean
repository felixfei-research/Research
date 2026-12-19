import IntrinsicCriticalPeriodicJets
import WholePath

open Set Filter Topology Function Metric AddCircle
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg SmoothLift)

theorem ClampedLeg.log_coordinates {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    (L.logPeriodic.circ s (L.phi (s,x))).re =
      Real.log (VirasoroCircleLift.spacePartial L.phi (s,x)) := by
  rw [L.logPeriodic.circ_eval]
  change L.logEuler (s,L.phi (s,x)) = _
  rw [L.logEuler_eq,L.phi_eq,(p.lift (L.time s)).leftInv,L.jac_eq]
  rfl

theorem ClampedLeg.original_jets {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    (b : ℝ→CircleProfile) (hloc : L.logPeriodic.circ =ᶠ[𝓝 t] b) :
    ∃ J : CriticalJetChart b (L.eulerPeriodic.circ t) t,
      J.chart = L.logPeriodic.circ ∧ J.dt=L.logPeriodic.dt.circ ∧
      J.dx=L.logPeriodic.dx.circ ∧ J.ux=L.eulerPeriodic.dx.circ t := by
  let H := L.logPeriodic
  let W := L.eulerPeriodic
  obtain ⟨r,hr,hlocal⟩ := Metric.eventually_nhds_iff.mp hloc
  let I := ball t r
  have hc : Continuous (fun s : ℝ => ‖H.dx.dx.circ s‖) := H.dx.dx.circ_continuous.norm
  have hd : Continuous (fun s : ℝ => ‖H.dt.dx.dx.circ s‖) := H.dt.dx.dx.circ_continuous.norm
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t r).image hc).bddAbove
  obtain ⟨D,hD⟩ := ((isCompact_closedBall t r).image hd).bddAbove
  have hi : IsPreconnected I := (convex_ball t r).isPreconnected
  let J : CriticalJetChart b (W.circ t) t :=
    { chart := H.circ
      dt := H.dt.circ
      dx := H.dx.circ
      dxx := H.dx.dx.circ
      dtx := H.dt.dx.circ
      dtxx := H.dt.dx.dx.circ
      dxxx := H.dx.dx.dx.circ t
      ux := W.dx.circ t
      I := I
      openI := isOpen_ball
      connI := hi
      tI := mem_ball_self hr
      agrees := fun s hs => hlocal (show dist s t<r from hs)
      dtContinuous := H.dt.circ_continuous
      dtime := fun x s => H.circ_dt s x
      dspace := fun s x => H.circ_dx s x
      dspace2 := fun s x => H.dx.circ_dx s x
      dtimeSpace := fun s x => H.dt.circ_dx s x
      dtimeSpace2 := fun s x => H.dt.dx.circ_dx s x
      dspace3 := fun x => H.dx.dx.circ_dx t x
      du := fun x => W.circ_dx t x
      C := C
      D := D
      boundC := fun s hs => hC ⟨s,ball_subset_closedBall hs,rfl⟩
      boundD := fun s hs => hD ⟨s,ball_subset_closedBall hs,rfl⟩ }
  exact ⟨J,rfl,rfl,rfl,rfl⟩

#print axioms ClampedLeg.original_jets
end VirasoroCritical
