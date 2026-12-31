import SteklovBodyHausdorffDiameter
import SteklovSimilarityAffine
noncomputable section
open Set Filter Metric
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_iso_clm_norm_le (U : Plane≃ₗᵢ[ℝ] Plane) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖U x‖≤1*‖x‖
  simp

theorem steklov_affine_compact_subseq (U : ℕ→Plane≃ₗᵢ[ℝ]Plane) (b : ℕ→Plane)
    (hB : ∃ B:ℝ,0≤B ∧ ∀ᶠ n in atTop,‖b n‖≤B) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∃ V : Plane≃ₗᵢ[ℝ]Plane,∃ c : Plane,
      Tendsto (fun n=>(U (φ n)).toContinuousLinearEquiv.toContinuousLinearMap) atTop
        (𝓝 V.toContinuousLinearEquiv.toContinuousLinearMap) ∧ Tendsto (fun n=>b (φ n)) atTop (𝓝 c) := by
  obtain ⟨B,hB0,hB⟩:=hB
  let X := (Plane→L[ℝ]Plane)×Plane
  let z (n : ℕ):X:=((U n).toContinuousLinearEquiv.toContinuousLinearMap,b n)
  have hz : ∀ᶠ n in atTop,z n∈closedBall (0:X) (max 1 B) := by
    filter_upwards [hB] with n hn
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max (steklov_iso_clm_norm_le (U n)) hn
  obtain ⟨N,hN⟩:=eventually_atTop.1 hz
  obtain ⟨v,_,ψ,hψ,hlim⟩:=(isCompact_closedBall (0:X) (max 1 B)).tendsto_subseq
    (x:=fun n=>z (n+N)) (fun n=>hN _ (by omega))
  let φ n:=ψ n+N
  have hφ : StrictMono φ:=fun i j hij=>Nat.add_lt_add_right (hψ hij) N
  have h1 : Tendsto (fun n=>(U (φ n)).toContinuousLinearEquiv.toContinuousLinearMap) atTop (𝓝 v.1) := by simpa [z,φ,Function.comp_def] using (continuous_fst.continuousAt.tendsto.comp hlim)
  have h2 : Tendsto (fun n=>b (φ n)) atTop (𝓝 v.2) := by simpa [z,φ,Function.comp_def] using (continuous_snd.continuousAt.tendsto.comp hlim)
  have hNorm (x : Plane) : ‖v.1 x‖=‖x‖ := by
    have H:=((ContinuousLinearMap.apply ℝ Plane x).continuous.continuousAt.tendsto.comp h1).norm
    change Tendsto (fun n=>‖U (φ n) x‖) atTop (𝓝 ‖v.1 x‖) at H
    simp only [LinearIsometryEquiv.norm_map] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  let T : Plane→ₗᵢ[ℝ]Plane:=
    {toLinearMap:=v.1.toLinearMap,norm_map':=hNorm}
  have hSurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp T.injective
  let V:=LinearIsometryEquiv.ofSurjective T hSurj
  exact ⟨φ,hφ,V,v.2,h1,h2⟩
#print axioms steklov_affine_compact_subseq
end SharpSteklov
