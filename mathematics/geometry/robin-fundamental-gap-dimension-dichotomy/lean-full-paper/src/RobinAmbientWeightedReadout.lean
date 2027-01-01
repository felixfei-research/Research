import RobinWeakStrongInner
import RobinAlignedEndpointH1
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
variable {dim : ℕ}
theorem ambient_weighted_readout (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    (u : BulkL2 D.carrier) (f : Point dim→ℝ) :
    (∫ z,f z*ambientEmbed D A u z ∂BulkMeasure A.carrier)=∫ z,f z*u z ∂BulkMeasure D.carrier := by
  have H : (∫ z,f z*ambientEmbed D A u z ∂BulkMeasure A.carrier)=
      ∫ z,D.carrier.indicator (fun z=>f z*u z) z ∂BulkMeasure A.carrier := by
    apply integral_congr_ae
    filter_upwards [ambient_embed_ae D A u] with z hz
    rw [hz]
    by_cases h : z∈D.carrier <;> simp [h]
  rw [H,integral_indicator D.open_carrier.measurableSet]
  unfold BulkMeasure
  rw [Measure.restrict_restrict D.open_carrier.measurableSet,inter_eq_left.mpr hDA]
theorem ambient_weighted_product_readout (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    (u v : BulkL2 D.carrier) (f : Point dim→ℝ) :
    (∫ z,f z*ambientEmbed D A u z*ambientEmbed D A v z ∂BulkMeasure A.carrier)=
      ∫ z,f z*u z*v z ∂BulkMeasure D.carrier := by
  have H : (∫ z,f z*ambientEmbed D A u z*ambientEmbed D A v z ∂BulkMeasure A.carrier)=
      ∫ z,D.carrier.indicator (fun z=>f z*u z*v z) z ∂BulkMeasure A.carrier := by
    apply integral_congr_ae
    filter_upwards [ambient_embed_ae D A u,ambient_embed_ae D A v] with z hu hv
    rw [hu,hv]
    by_cases h : z∈D.carrier <;> simp [h]
  rw [H,integral_indicator D.open_carrier.measurableSet]
  unfold BulkMeasure
  rw [Measure.restrict_restrict D.open_carrier.measurableSet,inter_eq_left.mpr hDA]
theorem ambient_weighted_weak_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (u : ∀ n,BulkL2 (D n).carrier) (v : BulkL2 K.carrier)
    (hw : ∀ L : BulkL2 A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientEmbed (D n) A (u n))) atTop (𝓝 (L (ambientEmbed K A v))))
    {f : Point dim→ℝ} (hf : MemLp f 2 (BulkMeasure A.carrier)) :
    Tendsto (fun n=>∫ z,f z*u n z ∂BulkMeasure (D n).carrier) atTop (𝓝 (∫ z,f z*v z ∂BulkMeasure K.carrier)) := by
  have H:=hw (innerSL ℝ (hf.toLp f))
  change Tendsto (fun n=>⟪hf.toLp f,ambientEmbed (D n) A (u n)⟫_ℝ) atTop (𝓝 ⟪hf.toLp f,ambientEmbed K A v⟫_ℝ) at H
  simp_rw [fixed_memLp_inner hf,ambient_weighted_readout _ _ (hDA _)] at H
  rw [ambient_weighted_readout K A hKA] at H
  exact H
#print axioms ambient_weighted_readout
#print axioms ambient_weighted_product_readout
#print axioms ambient_weighted_weak_converges
end RobinFull
