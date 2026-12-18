import Mathlib.Analysis.Real.Pi.Bounds
import PiecewiseEndpoint
import FluidEnergy
import CriticalPairing
import TransportGeometry

open Set MeasureTheory AddCircle
open scoped ComplexConjugate
noncomputable section
namespace VirasoroCritical

abbrev period : ℝ := 2*Real.pi
abbrev CircleProfile := C(AddCircle period,ℂ)
local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩
def halfEnergy (b : CircleProfile) : ℝ :=
   ∑' k : ℤ, |(k:ℝ)| * ‖fourierCoeff b k‖^2
def homogeneousCritical (u : CircleProfile) : ℝ :=
  Real.sqrt (∑' k : ℤ, |(k:ℝ)|^3 * ‖fourierCoeff u k‖^2)
def fullCritical (u : CircleProfile) : ℝ :=
  Real.sqrt (∑' k : ℤ, (Real.sqrt (1+(k:ℝ)^2))^3 * ‖fourierCoeff u k‖^2)
def physicalPair (f g : CircleProfile) : ℝ :=
  ∫ x in (0:ℝ)..period, (f x * g x).re

theorem full_critical_dominates (u : CircleProfile)
    (h₀ : Summable fun k : ℤ => |(k:ℝ)|^3 * ‖fourierCoeff u k‖^2)
    (h₁ : Summable fun k : ℤ => (Real.sqrt (1+(k:ℝ)^2))^3 * ‖fourierCoeff u k‖^2) :
    homogeneousCritical u ^ 2 ≤ fullCritical u ^ 2 := by
  unfold homogeneousCritical fullCritical
  rw [Real.sq_sqrt (tsum_nonneg fun k => by positivity),
      Real.sq_sqrt (tsum_nonneg fun k => by positivity)]
  apply Summable.tsum_le_tsum _ _ h₁
  · intro k
    have H : |(k:ℝ)| ≤ Real.sqrt (1+(k:ℝ)^2) := by
      apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
      rw [sq_abs]
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) H 3) (sq_nonneg _)
  · exact h₀

theorem physicalPair_eq_haar (f g : CircleProfile) :
    physicalPair f g = period * (∫ x : AddCircle period, f x*g x ∂haarAddCircle).re := by
  unfold physicalPair
  have hc : Continuous fun x : AddCircle period => f x*g x := f.continuous.mul g.continuous
  have hi : Integrable (fun x : AddCircle period => f x*g x) haarAddCircle :=
    hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have HH := AddCircle.intervalIntegral_preimage period 0 (fun x : AddCircle period => (f x*g x).re)
  rw [zero_add] at HH
  rw [HH]
  have HR : (∫ x : AddCircle period, (f x*g x).re ∂haarAddCircle) =
      (∫ x : AddCircle period, f x*g x ∂haarAddCircle).re := integral_re hi
  rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,ENNReal.toReal_ofReal
    (show 0 ≤ period by unfold period; positivity), HR]
  rfl

theorem physical_pair_local (u ux b bx bxx bxxx : CircleProfile)
    (hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u y) (ux x) x)
    (hb : ∀ x : ℝ, HasDerivAt (fun y : ℝ => b y) (bx x) x)
    (hbx : ∀ x : ℝ, HasDerivAt (fun y : ℝ => bx y) (bxx x) x)
    (hbxx : ∀ x : ℝ, HasDerivAt (fun y : ℝ => bxx y) (bxxx x) x)
    (hu₂ : Summable fun k : ℤ => |(k:ℝ)|^3 * ‖fourierCoeff u k‖^2)
    (hb₂ : Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff b k‖^2) :
    |physicalPair ux bx| ≤ period * homogeneousCritical u * Real.sqrt (halfEnergy b) := by
  have hs : Summable (fun i : ℤ => |(i:ℝ)|^3 * ‖fourierCoeff u (-i)‖^2) := by
    simpa [Function.comp_def] using hu₂.comp_injective (neg_injective : Function.Injective (fun x : ℤ => -x))
  have he : (∑' i : ℤ, |(i:ℝ)|^3 * ‖fourierCoeff u (-i)‖^2) =
      ∑' i : ℤ, |(i:ℝ)|^3 * ‖fourierCoeff u i‖^2 := by
    simpa only [Equiv.neg_apply,Int.cast_neg,abs_neg] using
      (Equiv.neg ℤ).tsum_eq (fun i : ℤ => |(i:ℝ)|^3 * ‖fourierCoeff u i‖^2)
  have h := periodic_derivative_pairing_critical u ux b bx bxx bxxx hu hb hbx hbxx hs hb₂
  rw [he] at h
  rw [physicalPair_eq_haar,abs_mul,abs_of_nonneg (show 0 ≤ period by unfold period; positivity)]
  unfold homogeneousCritical halfEnergy
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (show 0 ≤ period by unfold period; positivity)).trans_eq (by ring)
#print axioms physical_pair_local
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

structure CriticalJetChart (b : ℝ → CircleProfile) (u : CircleProfile) (t : ℝ) where
  chart : ℝ → CircleProfile
  dt : ℝ → CircleProfile
  dx : ℝ → CircleProfile
  dxx : ℝ → CircleProfile
  dtx : ℝ → CircleProfile
  dtxx : ℝ → CircleProfile
  dxxx : CircleProfile
  ux : CircleProfile
  I : Set ℝ
  openI : IsOpen I
  connI : IsPreconnected I
  tI : t ∈ I
  agrees : ∀ s ∈ I, chart s = b s
  dtContinuous : Continuous dt
  dtime : ∀ x s, HasDerivAt (fun y => chart y x) (dt s x) s
  dspace : ∀ s (x : ℝ), HasDerivAt (fun y : ℝ => chart s y) (dx s x) x
  dspace2 : ∀ s (x : ℝ), HasDerivAt (fun y : ℝ => dx s y) (dxx s x) x
  dtimeSpace : ∀ s (x : ℝ), HasDerivAt (fun y : ℝ => dt s y) (dtx s x) x
  dtimeSpace2 : ∀ s (x : ℝ), HasDerivAt (fun y : ℝ => dtx s y) (dtxx s x) x
  dspace3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => dxx t y) (dxxx x) x
  du : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u y) (ux x) x
  C : ℝ
  D : ℝ
  boundC : ∀ s ∈ I, ‖dxx s‖ ≤ C
  boundD : ∀ s ∈ I, ‖dtxx s‖ ≤ D

def physicalEnergyRate {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    (J : CriticalJetChart b u t) : ℝ :=
   ∑' k : ℤ, 2 * |(k:ℝ)| * (conj (fourierCoeff (b t) k) * fourierCoeff (J.dt t) k).re

theorem chart_energy_eq {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    (J : CriticalJetChart b u t) :
    HasDerivAt (fun s => halfEnergy (b s)) (physicalEnergyRate J) t := by
  have H := actual_fourier_energy_from_jets
    J.chart J.dt J.dx J.dxx J.dtx J.dtxx J.dtContinuous J.dtime J.dspace J.dspace2
    J.dtimeSpace J.dtimeSpace2 J.openI J.connI J.tI J.boundC J.boundD
  rw [J.agrees t J.tI] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [J.openI.mem_nhds J.tI] with s hs
  rw [show (∑' k : ℤ, |(k:ℝ)| * ‖fourierCoeff (J.chart s) k‖^2) = halfEnergy (b s) by
    rw [J.agrees s hs]; rfl]

theorem chart_energy_bound {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    (J : CriticalJetChart b u t)
    (hreal : ∀ x, conj (u x) = u x)
    (hPDE : ∀ x, J.dt t x + u x * J.dx t x = J.ux x)
    (hu₂ : Summable fun k : ℤ => |(k:ℝ)|^3 * ‖fourierCoeff u k‖^2)
    (hb₂ : Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (b t) k‖^2) :
    physicalEnergyRate J ≤
      2*homogeneousCritical u*Real.sqrt (halfEnergy (b t)) +
        2*homogeneousCritical u*halfEnergy (b t) := by
  have hbS : Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (J.chart t) k‖^2 := by
    rw [J.agrees t J.tI]; exact hb₂
  have hm : Summable fun k : ℤ =>
      |(k:ℝ)| * ‖fourierCoeff (J.chart t) k‖ * ‖fourierCoeff (J.dt t) k‖ := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (summable_pair_majorant J.C J.D)
    intro k
    have hh := periodic_pair_majorant _ _ _ _ _ _
      (J.dspace t) (J.dspace2 t) (J.dtimeSpace t) (J.dtimeSpace2 t)
      (J.boundC t J.tI) (J.boundD t J.tI) k
    exact (by
      have H0 : 0 ≤ |(k:ℝ)| * ‖fourierCoeff (J.chart t) k‖ * ‖fourierCoeff (J.dt t) k‖ := by positivity
      linarith only [hh,H0] :
        |(k:ℝ)| * ‖fourierCoeff (J.chart t) k‖ * ‖fourierCoeff (J.dt t) k‖
          ≤ 2*J.C*J.D*(|(k:ℝ)|^3)⁻¹)
  have H := physical_energy_rhs u J.ux (J.chart t) (J.dx t) (J.dxx t) J.dxxx (J.dt t)
    hreal J.du (J.dspace t) (J.dspace2 t) J.dspace3 hPDE hu₂ hbS hm
  rw [J.agrees t J.tI] at H
  exact H
#print axioms chart_energy_eq
#print axioms chart_energy_bound
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

/-- A chart of a smooth circle lift at a regular time of a path.
Fields are classical jets, inverse/period identities, and the coordinate
chart relation, not transport, energy, or length inequalities. -/
structure ActualMotion {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    (Q : CriticalJetChart b u t) (A : ℝ → ℝ) where
  phi : ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ
  JT : ℝ → ℝ → ℝ
  psi : ℝ → ℝ
  K : ℝ → ℝ
  ellx : ℝ → ℝ
  mx : ℝ → ℝ
  eps : ℝ
  M : ℝ
  dA : ℝ
  epsPos : 0 < eps
  Jpos : ∀ s x, 0 < J s x
  Kpos : ∀ x, 0 < K x
  liftPeriod : ∀ x, phi t (x+period) = phi t x + period
  leftInv : Function.LeftInverse psi (phi t)
  rightInv : Function.RightInverse psi (phi t)
  phiX : ∀ x, HasDerivAt (phi t) (J t x) x
  psiX : ∀ x, HasDerivAt psi (K x) x
  phiT : ∀ x, HasDerivAt (fun s => phi s x) (u (phi t x)).re t
  jacT : ∀ s x, HasDerivAt (fun r => J r x) (JT s x) s
  mixed : ∀ x, HasDerivAt (fun y => (u (phi t y)).re) (JT t x) x
  jacContinuous : ∀ s, Continuous (J s)
  jacTContinuous : Continuous (JT t)
  ellX : ∀ x, HasDerivAt (fun y => Real.log (J t y)) (ellx x) x
  inverseLogX : ∀ x, HasDerivAt (fun y => Real.log (K y)) (mx x) x
  mxContinuous : Continuous mx
  bound : ∀ s ∈ Metric.ball t eps, ∀ y,
    ‖(JT s (psi y) / J s (psi y)) * mx y‖ ≤ M
  logProductPeriodic : Function.Periodic (fun x => JT t x / J t x * ellx x) period
  logCoordinate : ∀ s x, (Q.chart s (phi s x)).re = Real.log (J s x)
  actualSecondJet : ∀ x,
    HasFDerivAt (fun p : ℝ×ℝ => (Q.chart p.1 p.2).re)
      ((Q.dt t (phi t x)).re • ContinuousLinearMap.fst ℝ ℝ ℝ
       + (Q.dx t (phi t x)).re • ContinuousLinearMap.snd ℝ ℝ ℝ) (t,phi t x)
  uReal : ∀ x, (u x).im = 0
  uxReal : ∀ x, (Q.ux x).im = 0
  dxReal : ∀ x, (Q.dx t x).im = 0
  dtReal : ∀ x, (Q.dt t x).im = 0
  centerDerivative : HasDerivAt A dA t

def ActualMotion.rightCentral {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    {Q : CriticalJetChart b u t} {A : ℝ → ℝ} (G : ActualMotion Q A) : ℝ :=
  deriv (fun s => A s + (1/2:ℝ)*(∫ y in (0:ℝ)..period,
    Real.log (G.J s (G.psi y))*G.mx y)) t

theorem profile_transport_of_motion {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    {Q : CriticalJetChart b u t} {A : ℝ → ℝ} (G : ActualMotion Q A) :
    ∀ z, Q.dt t z + u z * Q.dx t z = Q.ux z := by
  have hr (x : ℝ) :
      (Q.dt t (G.phi t x)).re + (u (G.phi t x)).re * (Q.dx t (G.phi t x)).re =
        (Q.ux (G.phi t x)).re := by
    refine logjacobian_transport G.phi G.J (fun _ y => (u y).re)
      (fun s y => (Q.chart s y).re) x t (G.JT t x) _ _ _
      (G.phiT x) (G.phiX x) ?_ (G.jacT t x) (G.mixed x) (G.Jpos t x)
      ?_ ?_ (G.actualSecondJet x) (fun s => G.logCoordinate s x)
    · simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.du (G.phi t x)).hasFDerivAt).hasDerivAt
    · simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.dspace t (G.phi t x)).hasFDerivAt).hasDerivAt
    · simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.dtime (G.phi t x) t).hasFDerivAt).hasDerivAt
  intro z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨x, rfl⟩ := G.rightInv.surjective y
  apply Complex.ext
  · simpa [Complex.add_re,Complex.mul_re,G.uReal,G.dxReal] using hr x
  · simp [Complex.add_im,Complex.mul_im,G.dtReal,G.uReal,G.dxReal,G.uxReal]

theorem motion_center_identity {b : ℝ → CircleProfile} {u : CircleProfile} {t : ℝ}
    {Q : CriticalJetChart b u t} {A : ℝ → ℝ} (G : ActualMotion Q A) :
    HasDerivAt A (G.rightCentral + (1/2:ℝ)*physicalPair Q.ux (Q.dx t)) t := by
  let ell := fun s x => Real.log (G.J s x)
  let ellt := fun s x => G.JT s x / G.J s x
  have hellt (s x) : HasDerivAt (fun r => ell r x) (ellt s x) s := by
    simpa [ell,ellt,div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_log (ne_of_gt (G.Jpos s x))).comp s (G.jacT s x)
  have hell (s) : Continuous (ell s) := (G.jacContinuous s).log (fun x=>ne_of_gt (G.Jpos s x))
  have helt : Continuous (ellt t) :=
    G.jacTContinuous.div (G.jacContinuous t) (fun x => ne_of_gt (G.Jpos t x))
  have hℓxc : Continuous G.ellx := by
    have he (x : ℝ) : G.ellx x = (Q.dx t (G.phi t x)).re * G.J t x := by
      apply (G.ellX x).unique
      rw [show (fun y => Real.log (G.J t y)) = (fun y => (Q.chart t (G.phi t y)).re) from
        funext fun y => (G.logCoordinate t y).symm]
      have Hx : HasDerivAt (fun y : ℝ => (Q.chart t y).re) (Q.dx t (G.phi t x)).re (G.phi t x) := by
        simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.dspace t (G.phi t x)).hasFDerivAt).hasDerivAt
      exact Hx.comp x (G.phiX x)
    rw [funext he]
    have hphi : Continuous (G.phi t) := continuous_iff_continuousAt.mpr (fun x => (G.phiX x).continuousAt)
    exact (Complex.continuous_re.comp ((Q.dx t).continuous.comp ((AddCircle.continuous_mk' _).comp hphi))).mul
      (G.jacContinuous t)
  have H := frozen_bott_cocycle_derivative G.epsPos (G.phi t) G.psi (G.J t) G.K ell ellt
    G.ellx G.mx G.phiX G.psiX (G.jacContinuous t) G.liftPeriod G.leftInv G.rightInv
    (G.Jpos t) G.Kpos G.ellX G.inverseLogX hellt hell helt G.mxContinuous G.bound
    (helt.mul hℓxc) G.logProductPeriodic
  have HE : (∫ x in (0:ℝ)..period, ellt t x*G.ellx x) = physicalPair Q.ux (Q.dx t) := by
    have HR (x : ℝ) : HasDerivAt (fun y : ℝ => (Q.chart t y).re) (Q.dx t x).re x := by
      simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.dspace t x).hasFDerivAt).hasDerivAt
    have Hb : (∫ x in (0:ℝ)..period, ellt t x*G.ellx x) =
         ∫ x in (0:ℝ)..period, (Q.ux x).re*(Q.dx t x).re := by
      have hMix (x : ℝ) : G.JT t x = (Q.ux (G.phi t x)).re * G.J t x := by
        have Hx : HasDerivAt (fun y : ℝ => (u y).re) (Q.ux (G.phi t x)).re (G.phi t x) := by
          simpa using (Complex.reCLM.hasFDerivAt.comp _ (Q.du (G.phi t x)).hasFDerivAt).hasDerivAt
        exact (G.mixed x).unique (Hx.comp x (G.phiX x))
      apply characteristic_log_pairing (G.phi t) (G.J t) (ell t) _ _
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
  rw [HE] at H
  have hd := (G.centerDerivative.add H).deriv
  have hd' : G.rightCentral = G.dA + (-(1/2:ℝ)) * physicalPair Q.ux (Q.dx t) := hd
  rw [hd', show G.dA + (-(1/2:ℝ))*physicalPair Q.ux (Q.dx t) + (1/2:ℝ)*physicalPair Q.ux (Q.dx t)
    = G.dA by ring]
  exact G.centerDerivative
#print axioms profile_transport_of_motion
#print axioms motion_center_identity
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

structure PiecewiseVirasoroPath (T : ℝ) where
  joints : Finset ℝ
  A : ℝ → ℝ
  b : ℝ → CircleProfile
  u : ℝ → CircleProfile
  chart : ∀ t ∈ Ioo 0 T, t ∉ joints → CriticalJetChart b (u t) t
  motion : ∀ t (ht : t ∈ Ioo 0 T) (hn : t ∉ joints), ActualMotion (chart t ht hn) A
  initialCenter : A 0 = 0
  initialLogJacobian : b 0 = 0

instance (T : ℝ) (P : PiecewiseVirasoroPath T) (t : ℝ) : Decidable (t ∈ Ioo 0 T ∧ t ∉ P.joints) :=
  Classical.propDecidable _

def PiecewiseVirasoroPath.centralVelocity {T : ℝ} (P : PiecewiseVirasoroPath T) (t : ℝ) : ℝ :=
  if h : t ∈ Ioo 0 T ∧ t ∉ P.joints then (P.motion t h.1 h.2).rightCentral else 0

def PiecewiseVirasoroPath.logPair {T : ℝ} (P : PiecewiseVirasoroPath T) (t : ℝ) : ℝ :=
  if h : t ∈ Ioo 0 T ∧ t ∉ P.joints then
    physicalPair (P.chart t h.1 h.2).ux ((P.chart t h.1 h.2).dx t) else 0

def PiecewiseVirasoroPath.energyRate {T : ℝ} (P : PiecewiseVirasoroPath T) (t : ℝ) : ℝ :=
  if h : t ∈ Ioo 0 T ∧ t ∉ P.joints then physicalEnergyRate (P.chart t h.1 h.2) else 0

def PiecewiseVirasoroPath.speed {T : ℝ} (P : PiecewiseVirasoroPath T) (t : ℝ) : ℝ :=
  Real.sqrt (fullCritical (P.u t)^2 + P.centralVelocity t ^ 2)

def PiecewiseVirasoroPath.length {T : ℝ} (P : PiecewiseVirasoroPath T) : ℝ :=
  ∫ t in 0..T, P.speed t

structure ClassicalPathRegularity {T : ℝ} (P : PiecewiseVirasoroPath T) : Prop where
  centerContinuous : ContinuousOn P.A (Icc 0 T)
  energyContinuous : ContinuousOn (fun t => halfEnergy (P.b t)) (Icc 0 T)
  homFourier : ∀ t, Summable fun k : ℤ => |(k:ℝ)|^3 * ‖fourierCoeff (P.u t) k‖^2
  inhomFourier : ∀ t, Summable fun k : ℤ =>
    (Real.sqrt (1+(k:ℝ)^2))^3 * ‖fourierCoeff (P.u t) k‖^2
  logFourier : ∀ t, Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (P.b t) k‖^2
  homIntegrable : IntervalIntegrable (fun t => homogeneousCritical (P.u t)) volume 0 T
  homMeasurable : StronglyMeasurable (fun t => homogeneousCritical (P.u t))
  homContinuous : ∀ t ∈ Ioo 0 T, t ∉ P.joints → ContinuousAt (fun t => homogeneousCritical (P.u t)) t
  aIntegrable : IntervalIntegrable P.centralVelocity volume 0 T
  pairIntegrable : IntervalIntegrable P.logPair volume 0 T
  speedIntegrable : IntervalIntegrable P.speed volume 0 T

theorem actual_piecewise_critical_center_bound {T : ℝ} (hT : 0 ≤ T)
    (P : PiecewiseVirasoroPath T) (R : ClassicalPathRegularity P) :
    |P.A T| ≤ P.length + Real.pi * P.length^2 * Real.exp (Real.pi*P.length) := by
  apply piecewise_critical_center_bound P.joints hT Real.pi_pos.le P.A
    (fun t => halfEnergy (P.b t)) P.energyRate (fun t => homogeneousCritical (P.u t))
    (fun t => fullCritical (P.u t)) P.centralVelocity P.logPair P.initialCenter
  · simp [P.initialLogJacobian,halfEnergy,fourierCoeff]
  · exact R.centerContinuous
  · exact R.energyContinuous
  · intro t; exact tsum_nonneg fun _ => by positivity
  · intro t; exact Real.sqrt_nonneg _
  · intro t; exact full_critical_dominates _ (R.homFourier t) (R.inhomFourier t)
  · exact R.homIntegrable
  · exact R.homMeasurable
  · exact R.homContinuous
  · exact R.aIntegrable
  · exact R.pairIntegrable
  · exact R.speedIntegrable
  · intro t ht hn
    have H := motion_center_identity (P.motion t ht hn)
    simpa [PiecewiseVirasoroPath.centralVelocity, PiecewiseVirasoroPath.logPair,ht,hn] using H
  · intro t ht hn
    simpa [PiecewiseVirasoroPath.energyRate,ht,hn] using chart_energy_eq (P.chart t ht hn)
  · intro t ht hn
    let G := P.motion t ht hn
    have H := chart_energy_bound (P.chart t ht hn) (fun x => by
      apply Complex.ext
      · simp
      · simp [G.uReal x]) (profile_transport_of_motion G) (R.homFourier t) (R.logFourier t)
    rw [PiecewiseVirasoroPath.energyRate,dif_pos ⟨ht,hn⟩]
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    exact H.trans (add_le_add_left (by
      have J : 0 ≤ homogeneousCritical (P.u t) * halfEnergy (P.b t) := by
        apply mul_nonneg (Real.sqrt_nonneg _)
        exact tsum_nonneg fun _ => by positivity
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpi) J]) _)
  · intro t ht hn
    let J := P.chart t ht hn
    have hb : Summable fun k : ℤ => |(k:ℝ)| * ‖fourierCoeff (J.chart t) k‖^2 := by
      rw [J.agrees t J.tI]; exact R.logFourier t
    have H := physical_pair_local _ _ _ _ _ _ J.du (J.dspace t) (J.dspace2 t)
      J.dspace3 (R.homFourier t) hb
    rw [J.agrees t J.tI] at H
    simpa only [PiecewiseVirasoroPath.logPair, dif_pos (show t ∈ Ioo 0 T ∧ t ∉ P.joints from ⟨ht,hn⟩),period] using H

/-- Uniform positive lower bound for the actual critical length of all
admissible piecewise smooth paths to a prescribed nonzero center. -/
theorem actual_nonzero_center_separation (A : ℝ) (hA : A ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : ℝ), 0 ≤ T → ∀ P : PiecewiseVirasoroPath T,
      ClassicalPathRegularity P → P.A T = A → ε ≤ P.length := by
  obtain ⟨ε,hε,H⟩ := positive_radius_from_center_bound (C := Real.pi) hA
  refine ⟨ε,hε,fun T hT P R hend => ?_⟩
  have Hb := actual_piecewise_critical_center_bound hT P R
  rw [hend] at Hb
  exact H P.length (intervalIntegral.integral_nonneg_of_forall hT fun _ => Real.sqrt_nonneg _) Hb
#print axioms actual_piecewise_critical_center_bound
#print axioms actual_nonzero_center_separation
end VirasoroCritical
end
