import RobinAmbientGraph
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 1200000
theorem variable_graph_compact (A : Region dim) (D : ℕ→Region dim) (D₀ : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hball : ∀ n,ball c r⊆(D n).carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator D₀ z)))
    (u : ∀ n,H1 (D n)) (M : ℝ) (hM : ∀ n,‖u n‖≤M) :
    ∃ v : BulkGraph A.carrier,∃ φ : ℕ→ℕ,StrictMono φ ∧ ‖v‖≤M ∧
      (∀ L : BulkGraph A.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (ambientGraph (D (φ n)) A (u (φ n)))) atTop (𝓝 (L v))) ∧
      Tendsto (fun n=>massMap A.carrier (ambientGraph (D (φ n)) A (u (φ n)))) atTop (𝓝 (massMap A.carrier v)) := by
  obtain ⟨v,φ,hφ,hv,hw⟩:=endo_hilbert_weak_subseq (fun n=>ambientGraph (D n) A (u n)) M
    (fun n=>(ambient_graph_norm (D n) A (hDA n) (u n)).trans_le (hM n))
  refine ⟨v,φ,hφ,hv,hw,?_⟩
  have hD' : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D (φ n)) z) atTop (𝓝 (ambientIndicator D₀ z)) :=
    hD.mono fun z hz=>hz.comp hφ.tendsto_atTop
  have hm : ‖massMap A.carrier v‖≤M := by
    have H := bulk_graph_norm_sq A.carrier v
    have H' := pow_le_pow_left₀ (norm_nonneg _) hv 2
    apply le_of_sq_le_sq _ ((norm_nonneg _).trans hv)
    linarith only [H,H',Finset.sum_nonneg (fun i (_: i∈(Finset.univ : Finset (Fin dim)))=>sq_nonneg ‖partialMap A.carrier i v‖)]
  have hmW (L : BulkL2 A.carrier→L[ℝ]ℝ) : Tendsto
      (fun n=>L (ambientEmbed (D (φ n)) A (massMap (D (φ n)).carrier (u (φ n)).val))) atTop (𝓝 (L (massMap A.carrier v))) := by
    have H := hw (L.comp (massMap A.carrier))
    simpa only [ContinuousLinearMap.comp_apply,ambient_graph_mass] using H
  have H := variable_mass_strong A (D ∘ φ) D₀ (fun n=>hDA (φ n)) hr hR (fun n=>hball (φ n))
    (fun n=>hRadius (φ n)) hD' (fun n=>u (φ n)) M (fun n=>hM (φ n)) (massMap A.carrier v) hm hmW
  simpa only [Function.comp_apply,ambient_graph_mass] using H
#print axioms variable_graph_compact
end RobinFull
