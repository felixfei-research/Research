import IntrinsicCriticalActualMotion

open Set Filter Topology Function MeasureTheory AddCircle
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
local instance : Fact (0<period) := ⟨by unfold period; positivity⟩
open VirasoroDistance (BaseLeg SmoothLift turn centerDrift)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt)

theorem ClampedLeg.time_eq_self {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) :
    L.time t=t := by
  have H : t ∈ {s : ℝ | L.time s=s} := mem_of_mem_nhds L.timeLocal
  exact H

theorem ClampedLeg.eul_value {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    (ht : t∈Ioo 0 p.duration) (x : ℝ) :
    L.eulerPeriodic.circ t x = p.euler t x := by
  rw [L.eulerPeriodic.circ_eval]
  change (timePartial L.phi (t,L.inv (t,x)):ℂ)=_
  rw [L.inv_eq,L.time_eq_self,L.phiT_eq ht]
  rfl

theorem ClampedLeg.logJac_matches {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    (s x : ℝ) : L.logJacFamily.value (s,x) = (p.lift (L.time s)).ell x := by
  change Real.log (spacePartial L.phi (s,x))=_
  rw [L.jac_eq]
  rfl

theorem ClampedLeg.physical_log_derivatives {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    (ht : t∈Ioo 0 p.duration) (x : ℝ) :
    L.logJacFamily.dt.value (t,x)=p.ellT t x ∧
      L.logJacFamily.dx.value (t,x)=p.ellX t x := by
  have dt := timePartial_hasDerivAt L.logJacFamily.smooth t x
  have dx := spacePartial_hasDerivAt L.logJacFamily.smooth t x
  have htime : (fun s : ℝ => (p.lift s).ell x) =ᶠ[𝓝 t] (fun s => L.logJacFamily.value (s,x)) := by
    filter_upwards [L.timeLocal] with s hs
    rw [L.logJac_matches,hs]
    rfl
  have hspace : (fun y : ℝ => L.logJacFamily.value (t,y))=(p.lift t).ell := by
    funext y; rw [L.logJac_matches,L.time_eq_self]
  rw [hspace] at dx
  exact ⟨(dt.congr_of_eventuallyEq htime).unique (p.ellT_exact t ht x),
    dx.unique (p.ellX_exact t (Ioo_subset_Icc_self ht) x)⟩

theorem actual_paired_drift {b : ℝ→CircleProfile} {u : CircleProfile} {t : ℝ}
    {A : ℝ→ℝ} {Q : CriticalJetChart b u t} (G : ActualMotion Q A) :
    (∫ x in (0:ℝ)..period, (G.JT t x/G.J t x)*G.ellx x) =
      physicalPair Q.ux (Q.dx t) := by
  have HR (x : ℝ) : HasDerivAt (fun y : ℝ => (Q.chart t y).re) (Q.dx t x).re x := by
    simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.dspace t x).hasFDerivAt).hasDerivAt
  have Hb : (∫ x in (0:ℝ)..period, (G.JT t x/G.J t x)*G.ellx x) =
       ∫ x in (0:ℝ)..period, (Q.ux x).re*(Q.dx t x).re := by
    have hMix (x : ℝ) : G.JT t x = (Q.ux (G.phi t x)).re * G.J t x := by
      have Hx : HasDerivAt (fun y : ℝ => (u y).re) (Q.ux (G.phi t x)).re (G.phi t x) := by
        simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.du (G.phi t x)).hasFDerivAt).hasDerivAt
      exact (G.mixed x).unique (Hx.comp x (G.phiX x))
    apply characteristic_log_pairing (G.phi t) (G.J t) (fun x => Real.log (G.J t x)) _ _
      (fun x : ℝ => (Q.chart t x).re) (fun x : ℝ => (Q.dx t x).re) (fun x : ℝ => (Q.ux x).re)
      G.phiX (G.jacContinuous t) G.liftPeriod (fun x => (G.logCoordinate t x).symm)
      G.ellX HR (G.Jpos t) (G.JT t) hMix (fun _=>rfl)
    · exact Complex.continuous_re.comp (Q.ux.continuous.comp (AddCircle.continuous_mk' _))
    · exact Complex.continuous_re.comp ((Q.dx t).continuous.comp (AddCircle.continuous_mk' _))
    · intro x; exact congrArg (fun z : AddCircle period => (Q.ux z).re) (AddCircle.coe_add_period period x)
    · intro x; exact congrArg (fun z : AddCircle period => (Q.dx t z).re) (AddCircle.coe_add_period period x)
  rw [Hb]
  unfold physicalPair
  simp [Complex.mul_re,G.uxReal,G.dxReal]

theorem ClampedLeg.actual_leg_motion {p : BaseLeg} {t : ℝ}
    (L : ClampedLeg p t) (ht : t∈Ioo 0 p.duration)
    (b : ℝ→CircleProfile) (hloc : L.logPeriodic.circ =ᶠ[𝓝 t] b)
    {A : ℝ→ℝ} {dA : ℝ} (hA : HasDerivAt A dA t) :
    ∃ Q : CriticalJetChart b (L.eulerPeriodic.circ t) t,
      ∃ M : ActualMotion Q A, M.rightCentral=dA-p.drift t ∧
        (1/2:ℝ)*physicalPair Q.ux (Q.dx t)=p.drift t := by
  obtain ⟨Q,qChart,qDt,qDx,qUx⟩ := L.original_jets b hloc
  obtain ⟨M,hPhi,hJ,hJt,hEll,hAt⟩ := L.original_bott_motion hA Q qChart qDt qDx qUx
  have B := actual_paired_drift M
  have E : p.drift t = (1/2:ℝ)*physicalPair Q.ux (Q.dx t) := by
    unfold BaseLeg.drift centerDrift
    rw [←B,hJ,hJt,hEll]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    change p.ellT t x * p.ellX t x =
      (timePartial (spacePartial L.phi) (t,x)/spacePartial L.phi (t,x))*L.logJacFamily.dx.value (t,x)
    rw [←L.logJac_time_value,(L.physical_log_derivatives ht x).1,(L.physical_log_derivatives ht x).2]
  refine ⟨Q,M,?_,E.symm⟩
  have e := hA.unique (motion_center_identity M)
  linarith

#print axioms ClampedLeg.actual_leg_motion
end VirasoroCritical
