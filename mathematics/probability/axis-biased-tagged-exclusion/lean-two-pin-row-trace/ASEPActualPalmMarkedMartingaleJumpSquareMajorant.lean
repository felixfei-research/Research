import ASEPActualPalmMarkedMeshJumpInjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmFiniteJumpSquareMajorized (M:NNReal→ℝ) (l:NNReal→ℝ) (T:NNReal) (N:ℕ) (hN:T≤N)
    (S:Finset NNReal) (hS:∀t∈S,0<t∧t≤T)
    (hR:∀t∈S,Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[≥] (t:ℝ)) (𝓝 (M t)))
    (hL:∀t∈S,Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 (l t))):
    ENNReal.ofReal (∑t∈S,(M t-l t)^2)≤
      liminf (fun m:ℕ=>ENNReal.ofReal (∑i∈Finset.range (N*(m+1)),
        (M (actualPalmMarkedClippedMeshTime T (m+1) (i+1))-M (actualPalmMarkedClippedMeshTime T (m+1) i))^2)) atTop:=by
  let i:=fun m:ℕ=>actualPalmMeshCrossingIndex T N (m+1)
  let q:=fun m:ℕ=>actualPalmMarkedClippedMeshTime T (m+1)
  let f:=fun m j=>(M (q m (j+1))-M (q m j))^2
  have ht (t:NNReal) (ht:t∈S):Tendsto (fun m:ℕ=>f m (i m t)) atTop (𝓝 ((M t-l t)^2)):=by
    obtain ⟨H1,H2⟩:=actualPalmMeshCrossingIndexLimit T N hN t (hS t ht).1 (hS t ht).2
    have h1: Tendsto (fun m:ℕ=>M (q m (i m t))) atTop (𝓝 (l t)):=by
      simpa only [Function.comp_def,Real.toNNReal_coe] using (hL t ht).comp H1
    have h2: Tendsto (fun m:ℕ=>M (q m (i m t+1))) atTop (𝓝 (M t)):=by
      simpa only [Function.comp_def,Real.toNNReal_coe] using (hR t ht).comp H2
    exact (h2.sub h1).pow 2
  have hT:=ENNReal.tendsto_ofReal (tendsto_finset_sum S ht)
  rw [←hT.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards [actualPalmMeshCrossingEventuallyInjOn T N hN S hS] with m hm
    apply ENNReal.ofReal_le_ofReal
    rw [←Finset.sum_image hm]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨t,ht,he⟩:=Finset.mem_image.mp hj
      rw [←he,Finset.mem_range]
      exact (actualPalmMeshCrossingIndexBounds T N (m+1) hN (by omega) t (hS t ht).1 (hS t ht).2).1
    · exact fun _ _ _=>sq_nonneg _
  · exact isBoundedUnder_of ⟨0,fun _=>zero_le _⟩
  · exact ⟨⊤,fun _ _=>le_top⟩
#print axioms actualPalmFiniteJumpSquareMajorized
end
end ASEPTwoPin
