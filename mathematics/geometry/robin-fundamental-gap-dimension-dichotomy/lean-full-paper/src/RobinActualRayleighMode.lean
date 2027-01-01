import RobinActualRayleighCross
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000
theorem robin_rayleigh_mode (K : CenteredRegion dim) {β μ : ℝ} (hμ : 0<μ)
    (hMax : ∀ x : RobinEnergySpace K β,‖robinEnergyMass K β x‖^2≤μ*‖x‖^2)
    (x : RobinEnergySpace K β) (hx : robinTopRayleigh K β μ x) :
    endoGram (robinEnergyMass K β) x=μ•x := by
  let J := robinEnergyMass K β
  let z := endoGram J x-μ•x
  have H := robin_rayleigh_cross K hMax x hx z
  have HH := endo_gram_inner J z x
  change ⟪z.val,(endoGram J x).val⟫_ℝ=⟪J z,J x⟫_ℝ at HH
  change ⟪J x,J z⟫_ℝ=μ*⟪x.val,z.val⟫_ℝ at H
  rw [real_inner_comm (J x) (J z),H,real_inner_comm z.val x.val] at HH
  have hz : z.val=(endoGram J x).val-μ•x.val := rfl
  have h0 : ⟪z.val,z.val⟫_ℝ=0 := by
    nth_rw 2 [hz]
    rw [inner_sub_right,real_inner_smul_right]
    linarith only [HH]
  have hz0 : z=0 := by
    apply Subtype.ext
    rw [real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z.val])
  exact sub_eq_zero.mp hz0
#print axioms robin_rayleigh_mode
end RobinFull
