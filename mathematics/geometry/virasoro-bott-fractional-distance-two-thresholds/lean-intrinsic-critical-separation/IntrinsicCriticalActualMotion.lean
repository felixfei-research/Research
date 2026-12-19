import IntrinsicCriticalJetChart
import IntrinsicCriticalDifferential

open Set Filter Topology Function Metric AddCircle
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg SmoothLift turn)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt)

theorem ClampedLeg.phi_turn {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    L.phi (s,x+turn)=L.phi (s,x)+turn := by
  rw [L.phi_eq,L.phi_eq,(p.lift (L.time s)).equivariant]

theorem ClampedLeg.inv_turn {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    L.inv (s,x+turn)=L.inv (s,x)+turn := by
  rw [L.inv_eq,L.inv_eq,SmoothLift.inv_turn]

theorem ClampedLeg.jac_periodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s : ℝ) :
    Periodic (fun x => spacePartial L.phi (s,x)) turn := by
  intro x
  change spacePartial L.phi (s,x+turn) = spacePartial L.phi (s,x)
  rw [L.jac_eq,L.jac_eq,(p.lift (L.time s)).jac_periodic]

theorem ClampedLeg.inverseJac_positive {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    0 < spacePartial L.inv (s,x) := by
  have hD := spacePartial_hasDerivAt L.smoothInv s x
  have hI := spacePartial_hasDerivAt L.smoothPhi s (L.inv (s,x))
  have H := hI.comp x hD
  have he : (fun y : ℝ => L.phi (s,L.inv (s,y))) = id := funext fun y => by
    rw [L.phi_eq,L.inv_eq,(p.lift (L.time s)).rightInv]
    rfl
  -- The derivative scales the two genuine inverse Jacobians.
  change HasDerivAt (fun y : ℝ => L.phi (s,L.inv (s,y)))
    (spacePartial L.phi (s,L.inv (s,x)) * spacePartial L.inv (s,x)) x at H
  rw [he] at H
  have hOne := H.unique (hasDerivAt_id x)
  exact pos_of_mul_pos_right (hOne ▸ zero_lt_one) (L.jac_positive _).le

theorem ClampedLeg.inverseJac_periodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s : ℝ) :
    Periodic (fun x => spacePartial L.inv (s,x)) turn := by
  intro x
  have H := (spacePartial_hasDerivAt L.smoothInv s (x+turn)).comp x ((hasDerivAt_id x).add_const turn)
  change HasDerivAt (fun y : ℝ => L.inv (s,y+turn)) (spacePartial L.inv (s,x+turn)*1) x at H
  simp_rw [L.inv_turn,mul_one] at H
  exact H.unique ((spacePartial_hasDerivAt L.smoothInv s x).add_const turn)

def ClampedLeg.logJacFamily {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) : SmoothPeriodicFamily :=
  ⟨fun q=>Real.log (spacePartial L.phi q),
    (spacePartial_smooth L.smoothPhi).log (fun q=>(L.jac_positive q).ne'),
    fun s x => congrArg Real.log (L.jac_periodic s x)⟩

def ClampedLeg.inverseLogJacFamily {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) : SmoothPeriodicFamily :=
  ⟨fun q=>Real.log (spacePartial L.inv q),
    (spacePartial_smooth L.smoothInv).log (fun q=>(L.inverseJac_positive q.1 q.2).ne'),
    fun s x => congrArg Real.log (L.inverseJac_periodic s x)⟩

theorem ClampedLeg.logJac_time_value {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    L.logJacFamily.dt.value (s,x) =
      timePartial (spacePartial L.phi) (s,x) / spacePartial L.phi (s,x) := by
  have H := timePartial_hasDerivAt L.logJacFamily.smooth s x
  have J := timePartial_hasDerivAt (spacePartial_smooth L.smoothPhi) s x
  exact H.unique (by
    change HasDerivAt (fun r : ℝ => Real.log (spacePartial L.phi (r,x))) _ s
    simpa [div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_log (L.jac_positive (s,x)).ne').comp s J)

end VirasoroCritical

namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg SmoothLift turn)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt)

theorem ClampedLeg.euler_along {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    L.euler (s,L.phi (s,x)) = timePartial L.phi (s,x) := by
  change timePartial L.phi (s,L.inv (s,L.phi (s,x))) = _
  rw [L.inv_eq,L.phi_eq,(p.lift (L.time s)).leftInv]

theorem ClampedLeg.cocycle_derivative_bound {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) :
    ∃ M : ℝ, ∀ s ∈ Metric.ball t 1, ∀ y,
      ‖(timePartial (spacePartial L.phi) (s,L.inv (t,y)) /
        spacePartial L.phi (s,L.inv (t,y))) * L.inverseLogJacFamily.dx.value (t,y)‖≤M := by
  let F : ℝ×ℝ→ℝ := fun q => L.logJacFamily.dt.value (q.1,L.inv (t,q.2)) *
    L.inverseLogJacFamily.dx.value (t,q.2)
  have hF : ContDiff ℝ ∞ F :=
    (L.logJacFamily.dt.smooth.comp (contDiff_fst.prodMk
      (L.smoothInv.comp (contDiff_const.prodMk contDiff_snd)))).mul
      (L.inverseLogJacFamily.dx.smooth.comp (contDiff_const.prodMk contDiff_snd))
  have hp (s : ℝ) : Periodic (fun x => F (s,x)) turn := by
    intro x
    change L.logJacFamily.dt.value (s,L.inv (t,x+turn)) *
        L.inverseLogJacFamily.dx.value (t,x+turn) =
      L.logJacFamily.dt.value (s,L.inv (t,x)) * L.inverseLogJacFamily.dx.value (t,x)
    rw [L.inv_turn]
    congr 1
    · exact L.logJacFamily.dt.periodic s _
    · exact L.inverseLogJacFamily.dx.periodic t x
  obtain ⟨g,hg,hgF⟩ := periodic_real_profiles hF hp
  have hgc : Continuous (fun s : ℝ => ‖g s‖) := hg.norm
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t 1).image hgc).bddAbove
  refine ⟨M,fun s hs y => ?_⟩
  have H := (ContinuousMap.norm_coe_le_norm (g s) (y : PeriodicCircle)).trans
    (hM ⟨s,ball_subset_closedBall hs,rfl⟩)
  rw [hgF] at H
  change ‖(F (s,y) : ℂ)‖≤M at H
  simpa only [Complex.norm_real,F,L.logJac_time_value] using H

theorem ClampedLeg.original_bott_motion {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    {b : ℝ→CircleProfile} {A : ℝ→ℝ} {dA : ℝ}
    (dCenter : HasDerivAt A dA t)
    (Q : CriticalJetChart b (L.eulerPeriodic.circ t) t)
    (qChart : Q.chart=L.logPeriodic.circ) (qDt : Q.dt=L.logPeriodic.dt.circ)
    (qDx : Q.dx=L.logPeriodic.dx.circ) (qUx : Q.ux=L.eulerPeriodic.dx.circ t) :
    ∃ G : ActualMotion Q A,
      G.phi = (fun s x => L.phi (s,x)) ∧
      G.J = (fun s x => spacePartial L.phi (s,x)) ∧
      G.JT = (fun s x => timePartial (spacePartial L.phi) (s,x)) ∧
      G.ellx = (fun x => L.logJacFamily.dx.value (t,x)) ∧ G.dA=dA := by
  obtain ⟨M,hM⟩ := L.cocycle_derivative_bound
  refine ⟨{
    phi := fun s x => L.phi (s,x)
    J := fun s x => spacePartial L.phi (s,x)
    JT := fun s x => timePartial (spacePartial L.phi) (s,x)
    psi := fun x => L.inv (t,x)
    K := fun x => spacePartial L.inv (t,x)
    ellx := fun x => L.logJacFamily.dx.value (t,x)
    mx := fun x => L.inverseLogJacFamily.dx.value (t,x)
    eps := 1
    M := M
    dA := dA
    epsPos := zero_lt_one
    Jpos := fun s x => L.jac_positive (s,x)
    Kpos := L.inverseJac_positive t
    liftPeriod := L.phi_turn t
    leftInv := ?_
    rightInv := ?_
    phiX := spacePartial_hasDerivAt L.smoothPhi t
    psiX := spacePartial_hasDerivAt L.smoothInv t
    phiT := ?_
    jacT := timePartial_hasDerivAt (spacePartial_smooth L.smoothPhi)
    mixed := ?_
    jacContinuous := fun s => (spacePartial_smooth L.smoothPhi).continuous.curry_right
    jacTContinuous := (timePartial_smooth (spacePartial_smooth L.smoothPhi)).continuous.curry_right
    ellX := spacePartial_hasDerivAt L.logJacFamily.smooth t
    inverseLogX := spacePartial_hasDerivAt L.inverseLogJacFamily.smooth t
    mxContinuous := L.inverseLogJacFamily.dx.smooth.continuous.curry_right
    bound := hM
    logProductPeriodic := ?_
    logCoordinate := ?_
    actualSecondJet := ?_
    uReal := ?_
    uxReal := ?_
    dxReal := ?_
    dtReal := ?_
    centerDerivative := dCenter
    },rfl,rfl,rfl,rfl,rfl⟩
  · intro x
    change L.inv (t,L.phi (t,x))=x
    rw [L.inv_eq,L.phi_eq,(p.lift (L.time t)).leftInv]
  · intro x
    change L.phi (t,L.inv (t,x))=x
    rw [L.phi_eq,L.inv_eq,(p.lift (L.time t)).rightInv]
  · intro x
    rw [L.eulerPeriodic.circ_eval,Complex.ofReal_re]
    change HasDerivAt (fun s => L.phi (s,x)) (L.euler (t,L.phi (t,x))) t
    rw [L.euler_along]
    exact timePartial_hasDerivAt L.smoothPhi t x
  · intro x
    simp_rw [L.eulerPeriodic.circ_eval,Complex.ofReal_re]
    change HasDerivAt (fun y => L.euler (t,L.phi (t,y))) _ x
    simp_rw [L.euler_along]
    rw [←commuting_coordinate_partials L.smoothPhi]
    exact spacePartial_hasDerivAt (timePartial_smooth L.smoothPhi) t x
  · intro x
    change (timePartial (spacePartial L.phi) (t,x+turn) / spacePartial L.phi (t,x+turn)) *
      L.logJacFamily.dx.value (t,x+turn) =
      (timePartial (spacePartial L.phi) (t,x) / spacePartial L.phi (t,x)) *
      L.logJacFamily.dx.value (t,x)
    rw [←L.logJac_time_value,←L.logJac_time_value]
    congr 1
    · exact L.logJacFamily.dt.periodic t x
    · exact L.logJacFamily.dx.periodic t x
  · intro s x
    rw [qChart,L.log_coordinates]
  · intro x
    simp_rw [qChart,qDt,qDx,L.logPeriodic.circ_eval,L.logPeriodic.dt.circ_eval,
      L.logPeriodic.dx.circ_eval,Complex.ofReal_re]
    exact actual_second_jet L.logPeriodic.smooth (t,L.phi (t,x))
  · rintro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [L.eulerPeriodic.circ_eval,Complex.ofReal_im]
  · rintro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [qUx,L.eulerPeriodic.dx.circ_eval,Complex.ofReal_im]
  · rintro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [qDx,L.logPeriodic.dx.circ_eval,Complex.ofReal_im]
  · rintro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [qDt,L.logPeriodic.dt.circ_eval,Complex.ofReal_im]

#print axioms ClampedLeg.original_bott_motion
end VirasoroCritical
