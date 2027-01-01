import RobinPlanarStrictPositive
import RobinTopMode
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 500000

theorem planar_rep_positive_mass (K : CenteredRegion 2) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) (hlam : 0≤lam) (hU : u≠0)
    (hpos : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region u z) :
    ∀ᵐ z ∂BulkMeasure K.region.carrier,0<H1Mass K.region u z := by
  have H := (robin_rep_ae K hu hlam).trans (planar_mass_lp_ae K.region u)
  have H' := robin_plane_volumePreserving.quasiMeasurePreserving.ae H
  filter_upwards [ae_restrict_of_ae H',ae_restrict_mem K.region.open_carrier.measurableSet] with z hz hZ
  have hp := robin_planar_positive K hu hlam hU hpos (robinPlaneCLE z) (by
    change robinPlaneCLE.symm (robinPlaneCLE z)∈K.region.carrier
    rwa [ContinuousLinearEquiv.symm_apply_apply])
  change robinInteriorRep K u (robinPlaneCLE z)=planarZeroMass K.region u (robinPlaneCLE z) at hz
  unfold planarZeroMass at hz
  rw [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,indicator_of_mem hZ] at hz
  rwa [←hz]

section Generic
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
theorem mode_nonnegative_eigenvalue {J : H→L[ℝ]F} {μ : ℝ}
    (hbound : ∀ x,‖J x‖^2≤‖x‖^2) (hμ : 0<μ) {x : H} (hx0 : x≠0)
    (hx : endoGram J x=μ•x) : 0≤μ⁻¹-1 := by
  have H := hbound x
  rw [endo_gram_eigen_mass J hx] at H
  have hμ1 : μ≤1 := le_of_mul_le_mul_right (by simpa using H) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))
  exact sub_nonneg.mpr (by simpa only [inv_one] using (inv_le_inv₀ (show 0<(1:ℝ) by norm_num) hμ).2 hμ1)
end Generic

theorem robin_top_weak_nonnegative_eigenvalue (K : CenteredRegion 2) {β μ : ℝ} (hβ : 0≤β)
    (hμ : 0<μ) {x : RobinEnergySpace K β} (hx0 : x≠0)
    (hx : endoGram (robinEnergyMass K β) x=μ•x) :
    0≤μ⁻¹-1 ∧ WeakRobinEigen K β (μ⁻¹-1) ((robinEnergyEquiv K β).symm x) := by
  let u := (robinEnergyEquiv K β).symm x
  have hW : WeakRobinEigen K β (μ⁻¹-1) u := fun w=>robin_gram_weak_equation K hβ x hμ hx w
  refine ⟨?_,hW⟩
  have H := hW u
  have hB : 0≤robinBilinear K β u u := by
    unfold robinBilinear
    simp only [real_inner_self_eq_norm_sq]
    positivity
  have hpos : 0<‖H1Mass K.region u‖^2 := by
    apply sq_pos_of_ne_zero
    apply norm_ne_zero_iff.mpr
    intro h
    change robinEnergyMass K β x=0 at h
    exact hx0 ((robin_energy_mass_injective K β) (h.trans (map_zero (robinEnergyMass K β)).symm))
  rw [real_inner_self_eq_norm_sq] at H
  exact nonneg_of_mul_nonneg_left (H ▸ hB) hpos

theorem robin_top_pos_mass (K : CenteredRegion 2) {β μ : ℝ} (hβ : 0≤β)
    (hμ : 0<μ) {x : RobinEnergySpace K β} (hx0 : x≠0)
    (hx : endoGram (robinEnergyMass K β) x=μ•x)
    (hn : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤robinEnergyMass K β x z) :
    ∀ᵐ z ∂BulkMeasure K.region.carrier,0<robinEnergyMass K β x z := by
  obtain ⟨hLam,hW⟩:=robin_top_weak_nonnegative_eigenvalue K hβ hμ hx0 hx
  have hU : (robinEnergyEquiv K β).symm x≠0 := fun h=>hx0 ((robinEnergyEquiv K β).symm.injective (by simpa using h))
  exact planar_rep_positive_mass K hW hLam hU hn

#print axioms planar_rep_positive_mass
#print axioms robin_top_pos_mass
end RobinFull
