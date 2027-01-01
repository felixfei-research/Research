import RobinActualAbsolute
import RobinSpectralPhysical
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 500000

section Generic
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
theorem ground_threshold_from_prefix {J : H→L[ℝ]F} (P : EndoEigenPrefix J 1) :
    ∃ μ : ℝ,0<μ ∧ (∀ x : H,‖J x‖^2≤μ*‖x‖^2) ∧
    ∃ x : H,‖x‖=1 ∧ ‖J x‖^2=μ := by
  let i : Fin 1 := 0
  refine ⟨P.μ i,P.pos i,fun x=>P.maximal i x (fun j hj=>False.elim (by omega)),P.v i,P.orthonormal.norm_eq_one i,?_⟩
  have H := endo_gram_eigen_mass J (P.eigen i)
  rw [P.orthonormal.norm_eq_one i] at H
  simpa using H
end Generic

theorem ground_mass_threshold (K : CenteredRegion dim) (β : ℝ) :
    ∃ μ : ℝ,0<μ ∧ (∀ x : RobinEnergySpace K β,‖robinEnergyMass K β x‖^2≤μ*‖x‖^2) ∧
    ∃ x : RobinEnergySpace K β,‖x‖=1 ∧ ‖robinEnergyMass K β x‖^2=μ :=
  ground_threshold_from_prefix (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEigenPrefix K β 1)

theorem ground_nonnegative_mass (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) :
    ∃ μ : ℝ,0<μ ∧ (∀ x : RobinEnergySpace K β,‖robinEnergyMass K β x‖^2≤μ*‖x‖^2) ∧
    ∃ x : RobinEnergySpace K β,‖x‖=1 ∧ ‖robinEnergyMass K β x‖^2=μ ∧
      (∀ᵐ z ∂BulkMeasure K.region.carrier,0≤robinEnergyMass K β x z) := by
  obtain ⟨μ,hμ,hMax,x,hx,hM⟩:=ground_mass_threshold K β
  obtain ⟨y,hy,habs⟩:=robin_actual_absolute K hβ x
  have hMy : ‖robinEnergyMass K β y‖^2=μ := by rw [habs,absLp_norm,hM]
  have hY := hMax y
  rw [hMy] at hY
  have hy1 : ‖y‖=1 := by
    apply le_antisymm (hy.trans_eq hx)
    have H : 1≤‖y‖^2 := le_of_mul_le_mul_left (by simpa using hY) hμ
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa using H)
  refine ⟨μ,hμ,hMax,y,hy1,hMy,?_⟩
  rw [habs]
  filter_upwards [absLp_ae _ (robinEnergyMass K β x)] with z hz
  rw [hz]
  exact abs_nonneg _

#print axioms ground_mass_threshold
#print axioms ground_nonnegative_mass
end RobinFull
