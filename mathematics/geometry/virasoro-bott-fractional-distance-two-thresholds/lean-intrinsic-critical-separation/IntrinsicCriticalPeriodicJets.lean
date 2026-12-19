import IntrinsicCriticalLegFamily

open Set Filter Topology Function AddCircle
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
open VirasoroDistance (BaseLeg SmoothLift turn)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt)

theorem SmoothLift.inv_turn (L : SmoothLift) (x : ℝ) :
    L.inv (x+turn)=L.inv x+turn := by
  apply L.leftInv.injective
  rw [L.rightInv,L.equivariant,L.rightInv]

theorem ClampedLeg.logEuler_periodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s : ℝ) :
    Periodic (fun x => L.logEuler (s,x)) turn := by
  intro x
  change L.logEuler (s,x+turn) = L.logEuler (s,x)
  rw [L.logEuler_eq,L.logEuler_eq,SmoothLift.inv_turn,(p.lift (L.time s)).ell_periodic]

theorem ClampedLeg.phi_time_periodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s : ℝ) :
    Periodic (fun x => timePartial L.phi (s,x)) turn := by
  intro x
  have P (r : ℝ) : L.phi (r,x+turn)=L.phi (r,x)+turn := by
    rw [L.phi_eq,L.phi_eq,(p.lift (L.time r)).equivariant]
  have H := timePartial_hasDerivAt L.smoothPhi s (x+turn)
  simp_rw [P] at H
  exact H.unique ((timePartial_hasDerivAt L.smoothPhi s x).add_const _)

theorem ClampedLeg.euler_periodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s : ℝ) :
    Periodic (fun x => L.euler (s,x)) turn := by
  intro x
  change timePartial L.phi (s,L.inv (s,x+turn)) = timePartial L.phi (s,L.inv (s,x))
  rw [L.inv_eq,L.inv_eq,SmoothLift.inv_turn]
  exact L.phi_time_periodic s _

theorem spacePartial_periodic_from_smooth {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Periodic (fun x => f (t,x)) turn) (t : ℝ) :
    Periodic (fun x => spacePartial f (t,x)) turn := by
  intro x
  have H := (spacePartial_hasDerivAt hf t (x+turn)).comp x ((hasDerivAt_id x).add_const turn)
  have hM : (fun y : ℝ => f (t,y+turn))=(fun y => f (t,y)) := funext (hp t)
  have H' := hM ▸ (show HasDerivAt (fun y : ℝ => f (t,y+turn))
    (spacePartial f (t,x+turn)) x by simpa using H)
  exact H'.unique (spacePartial_hasDerivAt hf t x)

theorem timePartial_periodic_from_smooth {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Periodic (fun x => f (t,x)) turn) (t : ℝ) :
    Periodic (fun x => timePartial f (t,x)) turn := by
  intro x
  have hM : (fun y : ℝ => f (y,x+turn))=(fun y => f (y,x)) := funext fun y => hp y x
  exact (hM ▸ timePartial_hasDerivAt hf t (x+turn)).unique (timePartial_hasDerivAt hf t x)

theorem periodic_real_profiles {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Periodic (fun x => f (t,x)) turn) :
    ∃ g : ℝ→PeriodicProfile, Continuous g ∧ ∀ t (x : ℝ), g t x=(f (t,x):ℂ) :=
  periodic_profile_continuousMap (Complex.continuous_ofReal.comp hf.continuous)
    (fun t x => congrArg Complex.ofReal (hp t x))

#print axioms ClampedLeg.euler_periodic
#print axioms periodic_real_profiles
end VirasoroCritical

namespace VirasoroCritical
open VirasoroDistance (BaseLeg SmoothLift turn)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt)

structure SmoothPeriodicFamily where
  value : ℝ×ℝ→ℝ
  smooth : ContDiff ℝ ∞ value
  periodic : ∀ t, Function.Periodic (fun x => value (t,x)) turn

noncomputable def SmoothPeriodicFamily.circ (P : SmoothPeriodicFamily) : ℝ→PeriodicProfile :=
  (periodic_real_profiles P.smooth P.periodic).choose

theorem SmoothPeriodicFamily.circ_continuous (P : SmoothPeriodicFamily) : Continuous P.circ :=
  (periodic_real_profiles P.smooth P.periodic).choose_spec.1

theorem SmoothPeriodicFamily.circ_eval (P : SmoothPeriodicFamily) (t x : ℝ) :
    P.circ t x=(P.value (t,x):ℂ) :=
  (periodic_real_profiles P.smooth P.periodic).choose_spec.2 t x

def SmoothPeriodicFamily.dx (P : SmoothPeriodicFamily) : SmoothPeriodicFamily :=
  ⟨spacePartial P.value,spacePartial_smooth P.smooth,
    spacePartial_periodic_from_smooth P.smooth P.periodic⟩

def SmoothPeriodicFamily.dt (P : SmoothPeriodicFamily) : SmoothPeriodicFamily :=
  ⟨timePartial P.value,timePartial_smooth P.smooth,
    timePartial_periodic_from_smooth P.smooth P.periodic⟩

theorem SmoothPeriodicFamily.circ_dx (P : SmoothPeriodicFamily) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => P.circ t y) (P.dx.circ t x) x := by
  simp_rw [P.circ_eval,P.dx.circ_eval]
  exact ((spacePartial_hasDerivAt P.smooth t x).ofReal_comp)

theorem SmoothPeriodicFamily.circ_dt (P : SmoothPeriodicFamily) (t : ℝ) (x : PeriodicCircle) :
    HasDerivAt (fun s : ℝ => P.circ s x) (P.dt.circ t x) t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  simp_rw [P.circ_eval,P.dt.circ_eval]
  exact ((timePartial_hasDerivAt P.smooth t x).ofReal_comp)

def ClampedLeg.logPeriodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) :
    SmoothPeriodicFamily :=
  ⟨L.logEuler,L.logEuler_smooth,L.logEuler_periodic⟩

def ClampedLeg.eulerPeriodic {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) :
    SmoothPeriodicFamily :=
  ⟨L.euler,L.euler_smooth,L.euler_periodic⟩

#print axioms SmoothPeriodicFamily.circ_dt
end VirasoroCritical
