import RobinEnergyMassCompact
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000

def robinBilinear (K : CenteredRegion dim) (β : ℝ) (u w : H1 K.region) : ℝ :=
    (∑ i : Fin dim, ⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i w.val⟫_ℝ) +
      β*⟪H1Trace K u,H1Trace K w⟫_ℝ

theorem robin_energy_inner (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (u w : H1 K.region) :
    ⟪robinEnergyEmbedding K β u,robinEnergyEmbedding K β w⟫_ℝ =
    ⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ+robinBilinear K β u w := by
  change ⟪tracePhysical K (robinEnergyEmbedding K β u),tracePhysical K (robinEnergyEmbedding K β w)⟫_ℝ+
    ⟪traceValueMap K (robinEnergyEmbedding K β u),traceValueMap K (robinEnergyEmbedding K β w)⟫_ℝ=_
  rw [robinEnergy_bulk,robinEnergy_bulk,robinEnergy_trace,robinEnergy_trace,
    real_inner_smul_left,real_inner_smul_right,←mul_assoc,←pow_two,Real.sq_sqrt hβ]
  change (⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ+
      ∑ i : Fin dim,⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i w.val⟫_ℝ)+
    β*⟪H1Trace K u,H1Trace K w⟫_ℝ=_
  rw [robinBilinear,add_assoc]

theorem robin_gram_weak_equation (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β)
    (x : RobinEnergySpace K β) {μ : ℝ} (hμ : 0<μ)
    (hx : endoGram (robinEnergyMass K β) x=μ•x) (w : H1 K.region) :
    robinBilinear K β ((robinEnergyEquiv K β).symm x) w =
      (μ⁻¹-1)*⟪H1Mass K.region ((robinEnergyEquiv K β).symm x),H1Mass K.region w⟫_ℝ := by
  let u := (robinEnergyEquiv K β).symm x
  let y := robinEnergyEquiv K β w
  have H := endo_gram_inner (robinEnergyMass K β) y x
  rw [hx] at H
  change ⟪y.val,μ • x.val⟫_ℝ = ⟪robinEnergyMass K β y,robinEnergyMass K β x⟫_ℝ at H
  rw [real_inner_smul_right] at H
  have he : robinEnergyEmbedding K β u=x.val :=
    congrArg Subtype.val ((robinEnergyEquiv K β).apply_symm_apply x)
  have hw : (robinEnergyEquiv K β).symm y=w := (robinEnergyEquiv K β).symm_apply_apply w
  change μ*⟪y.val,x.val⟫_ℝ =
    ⟪H1Mass K.region ((robinEnergyEquiv K β).symm y),H1Mass K.region u⟫_ℝ at H
  rw [hw,←he,show y.val=robinEnergyEmbedding K β w from rfl,real_inner_comm (robinEnergyEmbedding K β u) (robinEnergyEmbedding K β w),
    robin_energy_inner K hβ u w,real_inner_comm (H1Mass K.region u) (H1Mass K.region w)] at H
  apply (mul_left_cancel₀ hμ.ne')
  rw [←mul_assoc,mul_sub,mul_inv_cancel₀ hμ.ne',mul_one]
  linarith

#print axioms robin_energy_inner
#print axioms robin_gram_weak_equation
end RobinFull
