import CircleInverseExtension
import SmoothLegs
import IntrinsicCriticalClamp
import IntrinsicCriticalProfiles

open Set Filter Topology Function
open scoped ContDiff

noncomputable section
namespace VirasoroCritical
open VirasoroDistance (BaseLeg SmoothLift turn)
open VirasoroCircleLift (spacePartial spacePartial_smooth spacePartial_hasDerivAt timePartial
  timePartial_smooth timePartial_hasDerivAt smooth_parameter_inverse_extension)

structure ClampedLeg (p : BaseLeg) (t : ℝ) where
  time : ℝ→ℝ
  timeSmooth : ContDiff ℝ ∞ time
  timeInLeg : ∀ s, time s∈Ioo 0 p.duration
  timeLocal : time =ᶠ[𝓝 t] id
  phi : ℝ×ℝ→ℝ
  inv : ℝ×ℝ→ℝ
  smoothPhi : ContDiff ℝ ∞ phi
  smoothInv : ContDiff ℝ ∞ inv
  phi_eq : ∀ s x, phi (s,x) = (p.lift (time s)).f x
  inv_eq : ∀ s x, inv (s,x) = (p.lift (time s)).inv x

theorem BaseLeg.clamped_exists (p : BaseLeg) (S : p.JointSmooth) {t : ℝ}
    (ht : t∈Ioo 0 p.duration) : Nonempty (ClampedLeg p t) := by
  obtain ⟨r,hr,hrin,hlocal⟩ := interior_leg_smooth_time_clamp ht
  obtain ⟨Φ,hΦ,hΦeq⟩ := S.liftExt
  let oldInv := fun q : ℝ×ℝ => (p.lift q.1).inv q.2
  have hJ (s : ℝ) (hs : s∈Icc 0 p.duration) (x : ℝ) :
      spacePartial Φ (s,x)=deriv (p.lift s).f x := by
    have h := spacePartial_hasDerivAt hΦ s x
    have he : (fun z : ℝ => Φ (s,z)) = (p.lift s).f :=
      funext fun z => hΦeq (x := (s,z)) ⟨hs,mem_univ _⟩
    rw [he] at h
    exact h.deriv.symm
  obtain ⟨Ψ,hΨ,hΨeq⟩ := smooth_parameter_inverse_extension isClosed_Icc
    (nonempty_Icc.mpr p.duration_pos.le) hΦ
    (B := oldInv) (fun s hs x => by
      change (p.lift s).inv (Φ (s,x))=x
      rw [hΦeq (x := (s,x)) ⟨hs,mem_univ _⟩,(p.lift s).leftInv])
    (fun s hs x => by
      change Φ (s,(p.lift s).inv x)=x
      rw [hΦeq (x := (s,(p.lift s).inv x)) ⟨hs,mem_univ _⟩]
      exact (p.lift s).rightInv x)
    (fun s hs x => by rw [hJ s hs x]; exact ((p.lift s).jacPos _).ne')
  let R : ℝ×ℝ→ℝ×ℝ := fun q => (r q.1,q.2)
  have hR : ContDiff ℝ ∞ R := (hr.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨⟨r,hr,hrin,hlocal,Φ ∘ R,Ψ ∘ R,hΦ.comp hR,hΨ.comp hR,
    fun s x => hΦeq (x := (r s,x)) ⟨Ioo_subset_Icc_self (hrin s),mem_univ _⟩,
    fun s x => hΨeq (r s) (Ioo_subset_Icc_self (hrin s)) x⟩⟩

theorem ClampedLeg.jac_eq {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    spacePartial L.phi (s,x) = deriv (p.lift (L.time s)).f x := by
  have h := spacePartial_hasDerivAt L.smoothPhi s x
  rw [show (fun z : ℝ => L.phi (s,z)) = (p.lift (L.time s)).f from funext (L.phi_eq s)] at h
  exact h.deriv.symm

theorem ClampedLeg.jac_positive {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (q : ℝ×ℝ) :
    0 < spacePartial L.phi q := by
  rcases q with ⟨s,x⟩
  rw [L.jac_eq]
  exact (p.lift _).jacPos _

theorem ClampedLeg.phiT_eq {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t)
    (ht : t∈Ioo 0 p.duration) (x : ℝ) :
    timePartial L.phi (t,x)=p.phiT t x := by
  have h := timePartial_hasDerivAt L.smoothPhi t x
  have H : (fun s : ℝ => L.phi (s,x)) =ᶠ[𝓝 t] (fun s => (p.lift s).f x) := by
    filter_upwards [L.timeLocal] with s hs
    rw [L.phi_eq,hs]
    rfl
  exact (h.congr_of_eventuallyEq H.symm).unique (p.phiT_exact t ht x)

def ClampedLeg.logEuler {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (q : ℝ×ℝ) : ℝ :=
  Real.log (spacePartial L.phi (q.1,L.inv q))

theorem ClampedLeg.logEuler_smooth {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) :
    ContDiff ℝ ∞ L.logEuler := by
  apply ((spacePartial_smooth L.smoothPhi).comp (contDiff_fst.prodMk L.smoothInv)).log
  intro q
  exact (L.jac_positive _).ne'

theorem ClampedLeg.logEuler_eq {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (s x : ℝ) :
    L.logEuler (s,x) = (p.lift (L.time s)).ell ((p.lift (L.time s)).inv x) := by
  unfold ClampedLeg.logEuler SmoothLift.ell
  rw [L.jac_eq,L.inv_eq]

def ClampedLeg.euler {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) (q : ℝ×ℝ) : ℝ :=
  timePartial L.phi (q.1,L.inv q)

theorem ClampedLeg.euler_smooth {p : BaseLeg} {t : ℝ} (L : ClampedLeg p t) :
    ContDiff ℝ ∞ L.euler :=
  (timePartial_smooth L.smoothPhi).comp (contDiff_fst.prodMk L.smoothInv)

#print axioms BaseLeg.clamped_exists
end VirasoroCritical
