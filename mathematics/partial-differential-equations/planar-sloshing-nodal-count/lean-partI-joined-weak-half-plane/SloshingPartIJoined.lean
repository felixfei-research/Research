import SloshingPhysical
import SloshingWeakLink

open MeasureTheory Set
namespace SloshingContact

open SloshingNeumann

/-- One coordinate chart for the shared physical eigenspace: the weak half-plane
input is indexed by its actual flux and trace, not by separately chosen data. -/
structure JoinedContactChart (E T V : Type*) [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) where
  b : ℝ → ℝ
  theta : ℝ
  eval : E →ₗ[ℝ] ℝ
  trace : E → ℝ → ℝ
  tangential : E → ℝ → ℝ
  energy : E → ℝ
  htheta : 0 < theta
  htheta1 : theta < 1
  measHeight : Measurable b
  heightBound : ∃ B : ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t ∧ b t ≤ B
  heightSupport : 0 < heightMeasure (Function.support b)
  corner : ∃ C ≥ 0, ∀ t > 0, 0 ≤ b t ∧ b t ≤ C * t ^ theta
  traceCont : ∀ u, Continuous (trace u)
  traceAtContact : ∀ u, eval u = trace u 0
  mass : ∀ u, IntegrableOn (fun t => heightWeight b t * (trace u t)^2) (Iio 0)
  finiteLength : IntegrableOn (heightWeight b) (Iio (0:ℝ))
  sobolev : ∀ u r, 1 < r → r ≤ 2 → HalfLp (flux b (trace u) lam) r →
    PowerNear (fun t => trace u (-t)-trace u 0) (1-1/r)
  hilbert : (ℝ → ℝ) → ℝ → ℝ
  hilbertSkew : ∀ g : ℝ → ℝ, (∀ x ≥ 0, g x = 0) → HalfLp g 2 →
    Integrable (fun x => g x * hilbert g x) ∧ (∫ x, g x * hilbert g x) = 0
  traceDerivative : ∀ u x, x < 0 → HasDerivAt (trace u) (tangential u x) x
  traceDerivativeCont : ∀ u, ContinuousOn (tangential u) (Iio 0)
  selfTest : ∀ u, energy u = lam * ∫ t in Iio (0:ℝ), heightWeight b t * trace u t ^ 2
  zeroEnergyZeroTrace : ∀ u, energy u = 0 → (∀ t < 0, trace u t = 0) → u = 0
  lift : E → Plane → ℝ
  test : T → ℝ → ℝ
  testDeriv : T → ℝ → ℝ
  volumeTestFn : V → Plane → ℝ
  weakNeumann : ∀ u : E,
    WeakNeumannInput (flux b (trace u) lam) (lift u) (trace u)
      T V test testDeriv volumeTestFn hilbert
  datumIntegrable : ∀ u : E, Integrable (fun t => (flux b (trace u) lam t : ℂ))
  datumMeanZero : ∀ u : E, (∫ t, (flux b (trace u) lam t : ℂ)) = 0
  datumMoment : ∀ u : E, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun t => |t|^δ * ‖(flux b (trace u) lam t : ℂ)‖)
  hausdorffYoung : ∀ u : E, ∃ p : ℝ, 2 < p ∧
    Integrable (fun t => ‖transform (fun x => (flux b (trace u) lam x : ℂ)) t‖^p)
  traceWeakDerivative : ∀ u : E,
    TangentialInDistributions (trace u) (tangential u) T test testDeriv
  derivativePairIntegrable : ∀ u : E, ∀ ψ : T,
    Integrable (fun t => tangential u t * test ψ t)
  hilbertPairIntegrable : ∀ u : E, ∀ ψ : T,
    Integrable (fun t => hilbert (flux b (trace u) lam) t * test ψ t)
  derivativeTestSeparates : ∀ u : E,
    (∀ ψ, pair (fun x => tangential u x + hilbert (flux b (trace u) lam) x) (test ψ) = 0) →
      (fun x => tangential u x + hilbert (flux b (trace u) lam) x) =ᵐ[volume] 0

theorem JoinedContactChart.same_mode_no_affine_and_link
    {E T V : Type*} [AddCommGroup E] [Module ℝ E]
    {lam : ℝ} (C : JoinedContactChart E T V lam) (u : E) :
    (∃ k, ∀ z, HalfPlaneTest z → C.lift u z = logPotential (flux C.b (C.trace u) lam) z + k) ∧
    C.tangential u =ᵐ[volume] (fun x => -C.hilbert (flux C.b (C.trace u) lam) x) := by
  obtain ⟨δ,hδ,hδ1,hM⟩ := C.datumMoment u
  obtain ⟨p,hp,hY⟩ := C.hausdorffYoung u
  have h := log_potential_actual_weak_normal_and_no_affine
    (flux C.b (C.trace u) lam) (C.lift u) (C.trace u) C.test C.testDeriv C.volumeTestFn C.hilbert
    (C.weakNeumann u) ((((physical_heightWeight_measurable C.b C.measHeight).const_mul lam).mul (C.traceCont u).measurable).indicator measurableSet_Iio) (C.datumIntegrable u) (C.datumMeanZero u) hδ hδ1 hM hp hY
  exact ⟨h.2.2.2.1,same_trace_actual_hilbert_derivative C.test C.testDeriv (C.trace u)
    (C.tangential u) (C.hilbert (flux C.b (C.trace u) lam))
    (C.traceWeakDerivative u) h.2.2.2.2 (C.derivativePairIntegrable u)
    (C.hilbertPairIntegrable u) (C.derivativeTestSeparates u)⟩

noncomputable def JoinedContactChart.toContactChart {E T V : Type*}
    [AddCommGroup E] [Module ℝ E] {lam : ℝ} (C : JoinedContactChart E T V lam) :
    WeakContactChart E lam where
  b := C.b
  theta := C.theta
  eval := C.eval
  trace := C.trace
  tangential := C.tangential
  energy := C.energy
  htheta := C.htheta
  htheta1 := C.htheta1
  measHeight := C.measHeight
  heightBound := C.heightBound
  heightSupport := C.heightSupport
  corner := C.corner
  traceCont := C.traceCont
  traceAtContact := C.traceAtContact
  mass := C.mass
  finiteLength := C.finiteLength
  sobolev := C.sobolev
  hilbert := C.hilbert
  hilbertSkew := C.hilbertSkew
  tangentialHilbert := fun u => (C.same_mode_no_affine_and_link u).2
  traceDerivative := C.traceDerivative
  traceDerivativeCont := C.traceDerivativeCont
  selfTest := C.selfTest
  zeroEnergyZeroTrace := C.zeroEnergyZeroTrace

/-- The identity of both chart values with the two endpoints of one original
free surface is explicit; the physical eigenspace is shared. -/
theorem actual_planar_sloshing_partI_from_weak_half_plane
    {E T V T' V' : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (left : JoinedContactChart E T V lam)
    (reflected : JoinedContactChart E T' V' lam)
    (physicalTrace : E → ℝ → ℝ) (pL pR : ℝ) (_hSurface : pL < pR)
    (hL : ∀ u : E, left.trace u 0 = physicalTrace u pL)
    (hR : ∀ u : E, reflected.trace u 0 = physicalTrace u pR)
    (hEig : ∃ u : E, u ≠ 0) :
    (∀ u ≠ 0, physicalTrace u pL ≠ 0 ∧ physicalTrace u pR ≠ 0) ∧
      Module.finrank ℝ E = 1 := by
  obtain ⟨h,hd⟩ := actual_planar_sloshing_contact_nonvanishing_and_simple hlam
    left.toContactChart reflected.toContactChart hEig
  refine ⟨fun u hu => ?_,hd⟩
  obtain ⟨hl,hr⟩ := h u hu
  change left.eval u ≠ 0 at hl
  change reflected.eval u ≠ 0 at hr
  rw [left.traceAtContact u, hL u] at hl
  exact ⟨hl,fun hz => hr ((reflected.traceAtContact u).trans ((hR u).trans hz))⟩

end SloshingContact
