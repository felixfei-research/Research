import RobinPlanarGroundSign
import RobinActualAbsolute
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

def robinTopRayleigh (K : CenteredRegion dim) (β μ : ℝ) (x : RobinEnergySpace K β) : Prop :=
  ‖robinEnergyMass K β x‖^2=μ*‖x‖^2

theorem robin_gram_rayleigh (K : CenteredRegion dim) {β μ : ℝ} (hβ : 0≤β) (hμ : 0<μ)
    (x : RobinEnergySpace K β) (hx : endoGram (robinEnergyMass K β) x=μ•x) :
    robinTopRayleigh K β μ x := by
  let u := (robinEnergyEquiv K β).symm x
  have H := robin_gram_weak_equation K hβ x hμ hx u
  change robinBilinear K β u u = (μ⁻¹-1)*⟪H1Mass K.region u,H1Mass K.region u⟫_ℝ at H
  rw [real_inner_self_eq_norm_sq] at H
  have hN := robin_energy_inner K hβ u u
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hN
  have he : robinEnergyEmbedding K β u=x.val :=
    congrArg Subtype.val ((robinEnergyEquiv K β).apply_symm_apply x)
  rw [he] at hN
  change ‖x‖^2=‖robinEnergyMass K β x‖^2+robinBilinear K β u u at hN
  change robinBilinear K β u u=(μ⁻¹-1)*‖robinEnergyMass K β x‖^2 at H
  unfold robinTopRayleigh
  rw [hN,H]
  rw [show ‖robinEnergyMass K β x‖^2+(μ⁻¹-1)*‖robinEnergyMass K β x‖^2=
      μ⁻¹*‖robinEnergyMass K β x‖^2 by ring,←mul_assoc,mul_inv_cancel₀ hμ.ne',one_mul]

theorem robin_abs_rayleigh (K : CenteredRegion dim) {β μ : ℝ} (hβ : 0≤β) (hμ : 0<μ)
    (hMax : ∀ x : RobinEnergySpace K β,‖robinEnergyMass K β x‖^2≤μ*‖x‖^2)
    (x : RobinEnergySpace K β) (hx : robinTopRayleigh K β μ x) :
    ∃ y : RobinEnergySpace K β,robinEnergyMass K β y=absLp (BulkMeasure K.region.carrier) (robinEnergyMass K β x) ∧
      robinTopRayleigh K β μ y := by
  obtain ⟨y,hy,habs⟩:=robin_actual_absolute K hβ x
  have hMy : ‖robinEnergyMass K β y‖^2=μ*‖x‖^2 := by
    rw [habs,absLp_norm]
    exact hx
  have hN : ‖x‖≤‖y‖ := by
    have H:=hMax y
    rw [hMy] at H
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left H hμ)
  have hyEq:=le_antisymm hy hN
  exact ⟨y,habs,by unfold robinTopRayleigh; rwa [hyEq]⟩

#print axioms robin_gram_rayleigh
#print axioms robin_abs_rayleigh
end RobinFull
