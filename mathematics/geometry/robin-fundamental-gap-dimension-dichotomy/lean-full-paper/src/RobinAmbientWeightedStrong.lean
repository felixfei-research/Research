import RobinAmbientWeightedReadout
import RobinConstantH1
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1100000
variable {dim : ℕ}
theorem ambient_weighted_strong_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (u : ∀ n,BulkL2 (D n).carrier) (v : BulkL2 K.carrier)
    (hu : Tendsto (fun n=>ambientEmbed (D n) A (u n)) atTop (𝓝 (ambientEmbed K A v)))
    (f : ℕ→Point dim→ℝ) (g : Point dim→ℝ)
    (hf : ∀ n,AEStronglyMeasurable (f n) (BulkMeasure A.carrier))
    (hg : AEStronglyMeasurable g (BulkMeasure A.carrier))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ n,∀ᵐ z ∂BulkMeasure A.carrier,|f n z|≤C)
    (hG : ∀ᵐ z ∂BulkMeasure A.carrier,|g z|≤C)
    (h : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n=>∫ z,f n z*u n z ∂BulkMeasure (D n).carrier) atTop (𝓝 (∫ z,g z*v z ∂BulkMeasure K.carrier)) := by
  let μ:=BulkMeasure A.carrier
  let U : BulkL2 A.carrier := (memLp_const (1:ℝ)).toLp (fun _=>1)
  let B (n : ℕ) := robinMulLp μ (f n) (hf n) C hC (hF n) U
  let G := robinMulLp μ g hg C hC hG U
  have hB:=robin_mul_Lp_tendsto μ f g hf hg C hC hF hG h U
  have hE (n : ℕ) : ⟪B n,ambientEmbed (D n) A (u n)⟫_ℝ=∫ z,f n z*u n z ∂BulkMeasure (D n).carrier := by
    rw [←ambient_weighted_readout (D n) A (hDA n)]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae μ (f n) (hf n) C hC (hF n) U,(memLp_const (μ:=μ) (p:=2) (1:ℝ)).coeFn_toLp] with z hz hU
    change B n z=f n z*U z at hz
    change U z=1 at hU
    rw [hz,hU,mul_one]
    simp [RCLike.inner_apply,mul_comm]
  have hG' : ⟪G,ambientEmbed K A v⟫_ℝ=∫ z,g z*v z ∂BulkMeasure K.carrier := by
    rw [←ambient_weighted_readout K A hKA,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae μ g hg C hC hG U,(memLp_const (μ:=μ) (p:=2) (1:ℝ)).coeFn_toLp] with z hz hU
    change G z=g z*U z at hz
    change U z=1 at hU
    rw [hz,hU,mul_one]
    simp [RCLike.inner_apply,mul_comm]
  have H : Tendsto (fun n=>⟪B n,ambientEmbed (D n) A (u n)⟫_ℝ) atTop (𝓝 ⟪G,ambientEmbed K A v⟫_ℝ):=hB.inner hu
  simpa only [hE,hG'] using H
#print axioms ambient_weighted_strong_converges
end RobinFull
