import ScottActualFreeKinetic
import ScottCoulombSpectatorOffset

namespace ScottKinetic
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace LinearPMap
variable {d:ℕ} {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
variable {ι:Type*} [Fintype ι]
local notation "P" => Lp H 2 (volume:Measure (Space d))
local notation "Q" => Lp V 2 (μ.prod (volume:Measure ScottActual.Space))
local notation "T" => actualFreeKinetic (H:=H) (d:=d)

/-- The literal finite signed Coulomb Hamiltonian on the Fourier H²
domain of the actual free kinetic operator. Each coordinate is supplied
as an isometric relabeling into a three-dimensional tag and a physical
coordinate graph witness. Its full kinetic self-adjointness is derived,
not supplied. -/
def actualFreeCoulombHamiltonian
    (J:ι→P≃ₗᵢ[ℂ] Q)(c:ι→Ω→ScottActual.Space)(hc:∀ j,Measurable (c j))
    (h:∀ j u,ScottFourier.CoulombCoordinateGraph μ T (J j) u)(z:ι→ℝ):
    P→ₗ.[ℂ] P:=
  ScottFourier.spectatorPerturbation T (ScottFourier.finiteCoulombPotential μ T J c hc h z)

set_option maxHeartbeats 1500000 in
theorem actual_free_coulomb_selfadjoint
    (J:ι→P≃ₗᵢ[ℂ] Q)(c:ι→Ω→ScottActual.Space)(hc:∀ j,Measurable (c j))
    (h:∀ j u,ScottFourier.CoulombCoordinateGraph μ T (J j) u)(z:ι→ℝ):
    IsSelfAdjoint (actualFreeCoulombHamiltonian μ J c hc h z):=by
  exact ScottFourier.actual_finite_coulomb_hamiltonian_selfadjoint μ
    T actual_free_kinetic_selfadjoint actual_free_kinetic_nonnegative J c hc h z

theorem actual_free_coulomb_domain
    (J:ι→P≃ₗᵢ[ℂ] Q)(c:ι→Ω→ScottActual.Space)(hc:∀ j,Measurable (c j))
    (h:∀ j u,ScottFourier.CoulombCoordinateGraph μ T (J j) u)(z:ι→ℝ)(u:P):
    u∈(actualFreeCoulombHamiltonian μ J c hc h z).domain ↔
    MemLp (fun k=>kineticWeight k • actualFourierUnitary u k) 2 volume:=Iff.rfl

set_option maxHeartbeats 1500000 in
theorem actual_free_coulomb_ionic_offset
    (J:ι→P≃ₗᵢ[ℂ] Q)(c:ι→Ω→ScottActual.Space)(hc:∀ j,Measurable (c j))
    (h:∀ j u,ScottFourier.CoulombCoordinateGraph μ T (J j) u)(z:ι→ℝ)
    {s E:ℝ}(hs:0<s)
    (hE:∀ u:(T).domain,E*‖(u:P)‖^2≤
      (⟪(u:P),T u+ScottFourier.finiteCoulombPotential μ T J c hc h z u⟫_ℂ).re):
    let B:=actualFreeCoulombHamiltonian μ J c hc h z
    let A:=ScottFourier.spectatorScaledOffset B s E
    IsSelfAdjoint A ∧ (∀ u:A.domain,0≤(⟪(u:P),A u⟫_ℂ).re):=by
  exact ScottFourier.actual_coulomb_spectator_offset μ T
    actual_free_kinetic_selfadjoint actual_free_kinetic_nonnegative J c hc h z hs hE

end
end ScottKinetic
#print axioms ScottKinetic.actual_free_coulomb_selfadjoint
#print axioms ScottKinetic.actual_free_coulomb_domain
#print axioms ScottKinetic.actual_free_coulomb_ionic_offset
