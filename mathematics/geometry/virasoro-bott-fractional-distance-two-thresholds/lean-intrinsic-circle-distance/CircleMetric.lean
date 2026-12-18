import CircleProject

open Real Set Function MeasureTheory Filter
open scoped ContDiff ENNReal Topology
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift BaseLeg CentralLeg)

theorem ProjectedLeg.same_euler {p : BaseLeg} (L : ProjectedLeg p) {t : ℝ}
    (ht : t ∈ Ioo 0 p.duration) : L.q.euler t = p.euler t := by
  have ht' : t ∈ Ioo 0 L.q.T := L.duration.symm ▸ ht
  have hc := Ioo_subset_Icc_self ht'
  have hphi (y : ℝ) : timePartial L.l.a (t,y) = p.phiT t y := by
    have E : (fun r => L.l.a (r,y)) =ᶠ[𝓝 t] (fun r => (p.lift r).f y) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
      exact congrArg (fun a : SmoothLift => a.f y) (L.same r (Ioo_subset_Icc_self hr))
    exact ((timePartial_hasDerivAt L.l.ha t y).congr_of_eventuallyEq E.symm).unique (p.phiT_exact t ht y)
  funext x
  rw [L.l.actual_euler t hc,hphi]
  unfold BaseLeg.euler
  rw [← L.same t hc]
  rfl

theorem ProjectedLeg.same_drift {p : BaseLeg} (L : ProjectedLeg p) {t : ℝ}
    (ht : t ∈ Ioo 0 p.duration) : L.q.drift t = p.drift t := by
  have ht' : t ∈ Ioo 0 L.q.T := L.duration.symm ▸ ht
  have hc := Ioo_subset_Icc_self ht'
  have hLog (r : ℝ) (hr : r ∈ Icc 0 L.q.T) (y : ℝ) :
      L.q.logExtension (r,y) = (p.lift r).ell y := by
    rw [L.l.log_eq r hr,L.l.liftAt_eq r hr,L.same r hr]
  have hT (x : ℝ) : timePartial L.q.logExtension (t,x) = p.ellT t x := by
    have E : (fun r => L.q.logExtension (r,x)) =ᶠ[𝓝 t] (fun r => (p.lift r).ell x) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
      exact hLog r (Ioo_subset_Icc_self hr) x
    exact ((timePartial_hasDerivAt L.q.logExtension_spec.1 t x).congr_of_eventuallyEq E.symm).unique
      (p.ellT_exact t ht x)
  have hX (x : ℝ) : spacePartial L.q.logExtension (t,x) = p.ellX t x := by
    have H := spacePartial_hasDerivAt L.q.logExtension_spec.1 t x
    rw [funext (hLog t hc)] at H
    exact H.unique (p.ellX_exact t (Ioo_subset_Icc_self ht) x)
  unfold IntrinsicBaseLeg.drift BaseLeg.drift
  simp_rw [hT,hX]

theorem ProjectedLeg.same_length {p : BaseLeg} (L : ProjectedLeg p) (s : ℝ) :
    L.q.length s = p.length s := by
  unfold IntrinsicBaseLeg.length BaseLeg.length
  rw [L.duration,← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  unfold IntrinsicBaseLeg.speed BaseLeg.baseSpeed
  rw [L.same_euler ht]

structure ProjectedCentralLeg (p : CentralLeg) where
  L : ProjectedLeg p.base
  q : IntrinsicCentralLeg
  base : q.base = L.q
  center : EqOn q.A p.A (Icc 0 p.base.duration)

def toProjectedCentralLeg {p : CentralLeg} (hp : p.JointSmooth) :
    ProjectedCentralLeg p :=
  let L := toProjectedLeg hp.baseSmooth
  ⟨L,⟨L.q,hp.centerExt.choose,hp.centerExt.choose_spec.1⟩,rfl,hp.centerExt.choose_spec.2⟩

theorem ProjectedCentralLeg.same_length {p : CentralLeg} (L : ProjectedCentralLeg p) (s : ℝ) :
    L.q.length s = p.length s := by
  unfold IntrinsicCentralLeg.length CentralLeg.length
  rw [L.base,L.L.duration,← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hA : deriv L.q.A t = p.At t := by
    have E : L.q.A =ᶠ[𝓝 t] p.A := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact L.center (Ioo_subset_Icc_self hr)
    exact (((L.q.hA.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq E.symm).unique
      (p.center_deriv t ht)
  unfold IntrinsicCentralLeg.speed CentralLeg.speed
  rw [L.base,L.L.same_euler ht,L.L.same_drift ht,hA]

#print axioms ProjectedLeg.same_length
#print axioms ProjectedCentralLeg.same_length
end VirasoroCircleLift
