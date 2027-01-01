import RobinAmbientPartialWeak
import RobinBoundedMulLp
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1050000
variable {dim : ℕ}
theorem ambient_weighted_product_limit (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (u v : ∀ n,BulkL2 (D n).carrier) (u₀ v₀ : BulkL2 K.carrier)
    (hU : Tendsto (fun n=>ambientEmbed (D n) A (u n)) atTop (𝓝 (ambientEmbed K A u₀)))
    (hV : ∀ L : BulkL2 A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientEmbed (D n) A (v n))) atTop (𝓝 (L (ambientEmbed K A v₀))))
    (C : ℝ) (hC : 0≤C) (hB : ∀ n,‖ambientEmbed (D n) A (v n)‖≤C)
    {f : Point dim→ℝ} (hf : AEStronglyMeasurable f (BulkMeasure A.carrier)) (M : ℝ) (hM : 0≤M)
    (hF : ∀ᵐ z ∂BulkMeasure A.carrier,|f z|≤M) :
    Tendsto (fun n=>∫ z,f z*u n z*v n z ∂BulkMeasure (D n).carrier) atTop
      (𝓝 (∫ z,f z*u₀ z*v₀ z ∂BulkMeasure K.carrier)) := by
  let μ:=BulkMeasure A.carrier
  let T:=robinMulCLM μ f hf M hM hF
  have hStrong : Tendsto (fun n=>T (ambientEmbed (D n) A (u n))) atTop (𝓝 (T (ambientEmbed K A u₀))):=
    T.continuous.continuousAt.tendsto.comp hU
  have H:=real_weak_strong_inner (fun n=>T (ambientEmbed (D n) A (u n))) (fun n=>ambientEmbed (D n) A (v n))
    (T (ambientEmbed K A u₀)) (ambientEmbed K A v₀) C hC hStrong hV hB
  have he (R : Region dim) (hRA : R.carrier⊆A.carrier) (u' v' : BulkL2 R.carrier) :
      ⟪T (ambientEmbed R A u'),ambientEmbed R A v'⟫_ℝ=∫ z,f z*u' z*v' z ∂BulkMeasure R.carrier := by
    rw [←ambient_weighted_product_readout R A hRA,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae μ f hf M hM hF (ambientEmbed R A u')] with z hz
    change T (ambientEmbed R A u') z=f z*ambientEmbed R A u' z at hz
    rw [hz]
    simp [RCLike.inner_apply,mul_comm]
  simpa only [he _ (hDA _),he _ hKA] using H
#print axioms ambient_weighted_product_limit
end RobinFull
