import RobinAmbientCutStrong
import RobinAmbientEmbedLinear
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem ambient_cut_embed (D A : Region dim) (u : BulkL2 D.carrier) :
    ambientCut D A (ambientEmbed D A u)=ambientEmbed D A u := by
  apply Lp.ext
  filter_upwards [ambient_cut_ae D A (ambientEmbed D A u),ambient_embed_ae D A u] with z h1 h2
  rw [h1]
  by_cases hz:z∈D.carrier
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz,h2,indicator_of_notMem hz]
theorem ambient_cut_restrict (D A : Region dim) (hDA : D.carrier⊆A.carrier) (u : BulkL2 A.carrier) :
    ambientEmbed D A (endoLpRestrict (Measure.restrict_mono hDA le_rfl) u)=ambientCut D A u := by
  let v := endoLpRestrict (Measure.restrict_mono hDA le_rfl) u
  have he := (ae_eq_restrict_iff_indicator_ae_eq D.open_carrier.measurableSet).mp
    (endo_Lp_restrict_coe (Measure.restrict_mono hDA le_rfl) u)
  apply Lp.ext
  filter_upwards [ambient_embed_ae D A v,ambient_cut_ae D A u,ae_restrict_of_ae (s:=A.carrier) he] with z h1 h2 h3
  rw [h1,h2,h3]
theorem ambient_cut_limit_mass (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator D₀ z)))
    (u : ∀ n,BulkL2 (D n).carrier) (v : BulkL2 A.carrier)
    (h : Tendsto (fun n=>ambientEmbed (D n) A (u n)) atTop (𝓝 v)) :
    ambientCut D₀ A v=v := by
  have H := ambient_cut_strong A D D₀ hD _ v h
  have he : (fun n=>ambientCut (D n) A (ambientEmbed (D n) A (u n)))=
      (fun n=>ambientEmbed (D n) A (u n)) := funext (fun n=>ambient_cut_embed (D n) A (u n))
  rw [he] at H
  exact tendsto_nhds_unique H h
#print axioms ambient_cut_embed
#print axioms ambient_cut_restrict
#print axioms ambient_cut_limit_mass
end RobinFull
