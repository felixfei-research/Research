import RobinAmbientWeightedReadout
import RobinPlanarSliceFlux
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1150000
variable {dim : ℕ}
theorem H1_partial_norm_le (K : Region dim) (u : H1 K) (i : Fin dim) :
    ‖partialMap K.carrier i u.val‖≤‖u‖ := by
  have H:=bulk_graph_norm_sq K.carrier u.val
  change ‖u‖^2=‖massMap K.carrier u.val‖^2+_ at H
  have hS : ‖partialMap K.carrier i u.val‖^2≤∑ j : Fin dim,‖partialMap K.carrier j u.val‖^2:=
    Finset.single_le_sum (fun j _=>sq_nonneg ‖partialMap K.carrier j u.val‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg u,norm_nonneg (partialMap K.carrier i u.val)]
theorem ambient_partial_limit_exact (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (u : ∀ n,H1 (D n)) (w : H1 K) (v : BulkGraph A.carrier)
    (hW : ambientRestrictGraph K A hKA v=w.val)
    (C : ℝ) (hC : 0≤C) (hB : ∀ n,‖u n‖≤C)
    (hw : ∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D n) A (u n))) atTop (𝓝 (L v)))
    (i : Fin dim) :
    ambientEmbed K A (partialMap K.carrier i w.val)=partialMap A.carrier i v ∧
    ∀ L : BulkL2 A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientEmbed (D n) A (partialMap (D n).carrier i (u n).val))) atTop
      (𝓝 (L (ambientEmbed K A (partialMap K.carrier i w.val)))) := by
  have hweak (L : BulkL2 A.carrier→L[ℝ]ℝ) : Tendsto (fun n=>L (ambientEmbed (D n) A (partialMap (D n).carrier i (u n).val))) atTop
      (𝓝 (L (partialMap A.carrier i v))) := by
    have H:=hw (L.comp (partialMap A.carrier i))
    simpa only [ContinuousLinearMap.comp_apply,ambient_graph_partial] using H
  have hBound (n : ℕ) : ‖ambientEmbed (D n) A (partialMap (D n).carrier i (u n).val)‖≤C :=
    (ambient_embed_norm_le _ _ _).trans ((H1_partial_norm_le (D n) (u n) i).trans (hB n))
  have H:=ambient_cut_limit_weak A D K hD (fun n=>partialMap (D n).carrier i (u n).val)
    (partialMap A.carrier i v) C hC hBound hweak
  have he : ambientEmbed K A (partialMap K.carrier i w.val)=partialMap A.carrier i v := by
    rw [←hW,ambient_restrict_graph_partial,ambient_cut_restrict K A hKA,H]
  exact ⟨he,fun L=>by rw [he];exact hweak L⟩
#print axioms H1_partial_norm_le
#print axioms ambient_partial_limit_exact
end RobinFull
