import CircleLeg
import SmoothLegs

open Real Set Function MeasureTheory
open scoped ContDiff ENNReal Topology
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift BaseLeg centerDrift)

theorem LegLift.jac_periodic {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) : Periodic (fun x => extSpeed p.U p.V (t,x)) turn := by
  intro x
  simpa only [l.actual_jac t ht] using (l.atTime t ht).jac_periodic x

def IntrinsicBaseLeg.logExtension (p : IntrinsicBaseLeg) : ℝ × ℝ → ℝ :=
  (closed_periodic_log_extension
    ((p.hU.mul (spacePartial_smooth p.hV)).sub (p.hV.mul (spacePartial_smooth p.hU)))
    p.hT p.hp (p.getLift.jac_periodic)).choose

theorem IntrinsicBaseLeg.logExtension_spec (p : IntrinsicBaseLeg) :
    ContDiff ℝ ∞ p.logExtension ∧ ∀ t ∈ Icc 0 p.T, ∀ x,
      p.logExtension (t,x) = log (extSpeed p.U p.V (t,x)) :=
  (closed_periodic_log_extension
    ((p.hU.mul (spacePartial_smooth p.hV)).sub (p.hV.mul (spacePartial_smooth p.hU)))
    p.hT p.hp (p.getLift.jac_periodic)).choose_spec

def LegLift.liftAt {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ) : SmoothLift :=
  if ht : t ∈ Icc 0 p.T then l.atTime t ht else SmoothLift.idLift

theorem LegLift.liftAt_eq {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) : l.liftAt t = l.atTime t ht := dif_pos ht

theorem LegLift.log_eq {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) (x : ℝ) :
    p.logExtension (t,x) = (l.liftAt t).ell x := by
  rw [p.logExtension_spec.2 t ht, l.actual_jac t ht, l.liftAt_eq t ht]
  rfl

theorem LegLift.logTime_periodic {p : IntrinsicBaseLeg} (l : LegLift p) (t : ℝ)
    (ht : t ∈ Icc 0 p.T) : Periodic (fun x => timePartial p.logExtension (t,x)) turn := by
  intro x
  have H := timePartial_hasDerivAt p.logExtension_spec.1 t x
  have K := timePartial_hasDerivAt p.logExtension_spec.1 t (x+turn)
  have D := uniqueDiffOn_Icc p.hT t ht
  have hP (r : ℝ) (hr : r ∈ Icc 0 p.T) :
      p.logExtension (r,x+turn) = p.logExtension (r,x) := by
    rw [l.log_eq r hr,l.log_eq r hr,(l.liftAt r).ell_periodic x]
  have H' := H.hasDerivWithinAt.congr (fun r hr => hP r hr) (hP t ht)
  exact (K.hasDerivWithinAt.derivWithin D).symm.trans (H'.derivWithin D)

def LegLift.toBaseLeg {p : IntrinsicBaseLeg} (l : LegLift p) : BaseLeg where
  duration := p.T
  duration_pos := p.hT
  lift := l.liftAt
  phiT t x := timePartial l.a (t,x)
  ellT t x := timePartial p.logExtension (t,x)
  ellX t x := spacePartial p.logExtension (t,x)
  phi_cont := l.ha.continuous.continuousOn.congr (fun q hq => by rw [l.liftAt_eq q.1 hq.1]; rfl)
  phiT_cont := (timePartial_smooth l.ha).continuous.continuousOn
  ell_cont := p.logExtension_spec.1.continuous.continuousOn.congr
    (fun q hq => (l.log_eq q.1 hq.1 q.2).symm)
  ellT_cont := (timePartial_smooth p.logExtension_spec.1).continuous.continuousOn
  ellX_cont := (spacePartial_smooth p.logExtension_spec.1).continuous.continuousOn
  ellT_periodic := l.logTime_periodic
  ellX_exact t ht x := (funext (l.log_eq t ht)) ▸ spacePartial_hasDerivAt p.logExtension_spec.1 t x
  phiT_exact t ht x := by
    apply (timePartial_hasDerivAt l.ha t x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [l.liftAt_eq r (Ioo_subset_Icc_self hr)]; rfl
  ellT_exact t ht x := by
    apply (timePartial_hasDerivAt p.logExtension_spec.1 t x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (l.log_eq r (Ioo_subset_Icc_self hr) x).symm

theorem LegLift.toBaseLeg_jointSmooth {p : IntrinsicBaseLeg} (l : LegLift p) :
    l.toBaseLeg.JointSmooth := by
  refine ⟨⟨l.a,l.ha,?_⟩,⟨p.logExtension,p.logExtension_spec.1,?_⟩,
    VirasoroDistance.SmoothExt.of_global (timePartial_smooth p.logExtension_spec.1),
    VirasoroDistance.SmoothExt.of_global (spacePartial_smooth p.logExtension_spec.1)⟩
  · intro q hq
    change l.a q = (l.liftAt q.1).f q.2
    rw [l.liftAt_eq q.1 hq.1]; rfl
  · intro q hq
    exact l.log_eq q.1 hq.1 q.2

def IntrinsicBaseLeg.speed (p : IntrinsicBaseLeg) (s t : ℝ) : ℝ≥0∞ :=
  let E := VirasoroCollapse.normSq s (p.euler t)
  if E = (⊤ : ℝ≥0∞) then ⊤ else ENNReal.ofReal (Real.sqrt E.toReal)

def IntrinsicBaseLeg.length (p : IntrinsicBaseLeg) (s : ℝ) :=
  ∫⁻ t in Icc 0 p.T, p.speed s t

def IntrinsicBaseLeg.drift (p : IntrinsicBaseLeg) (t : ℝ) : ℝ :=
  centerDrift (fun x => timePartial p.logExtension (t,x)) (fun x => spacePartial p.logExtension (t,x))

theorem LegLift.base_length {p : IntrinsicBaseLeg} (l : LegLift p) (s : ℝ) :
    l.toBaseLeg.length s = p.length s := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hE : l.toBaseLeg.euler t = p.euler t := by
    funext x
    rw [l.actual_euler t ht]
    unfold BaseLeg.euler
    change (timePartial l.a (t,(l.liftAt t).inv x) : ℂ) = _
    rw [l.liftAt_eq t ht]
    rfl
  unfold BaseLeg.baseSpeed IntrinsicBaseLeg.speed
  rw [hE]

#print axioms LegLift.toBaseLeg_jointSmooth
#print axioms LegLift.base_length
end VirasoroCircleLift
