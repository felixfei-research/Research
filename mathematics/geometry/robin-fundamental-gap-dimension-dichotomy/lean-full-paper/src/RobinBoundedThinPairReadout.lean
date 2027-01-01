import RobinBoundedThinPair
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1550000
theorem bounded_thin_pair_readout (K : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ : ∀ n,0≤β n) {M : ℝ} (hM : 0≤M)
    (hRatio : ∀ n,β n/alignedThickness (K n)≤M)
    (hThin : Tendsto (fun n=>alignedThickness (K n)) atTop (𝓝 0)) :
    ∃ (u : (n:ℕ)→Fin 2→H1 (alignedRobinRegion (K n))) (J : Region 2)
      (c : Point 2) (φ : ℕ→ℕ) (w : Fin 2→H1 J) (v : Fin 2→BulkGraph planarAmbientTwo.carrier),
      StrictMono φ ∧
      (∀ n,Orthonormal ℝ (H1Mass (alignedRobinRegion (K n))∘u n)) ∧
      (∀ n i,‖boundedThinLift (K n) (u n i)‖≤Real.sqrt (1+boundedTrialUpper M)) ∧
      (∀ n i,WeakRobinEigen (alignedRobinCentered (K n)) (β n)
        (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val) (u n i)) ∧
      (∀ i,partialMap J.carrier 1 (w i).val=0) ∧
      Orthonormal ℝ (H1Mass J∘w) ∧
      ∃ (hJA : J.carrier⊆planarAmbientTwo.carrier),
        ball c (1/256:ℝ)⊆J.carrier ∧
        (∀ n,ball c (1/256:ℝ)⊆(boundedThinRegion (K (φ n))).carrier) ∧
        Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (K (φ n))).carrier) (closure J.carrier)) atTop (𝓝 0) ∧
        (∀ i,ambientRestrictGraph J planarAmbientTwo hJA (v i)=(w i).val) ∧
        (∀ i (L : BulkGraph planarAmbientTwo.carrier→L[ℝ]ℝ),Tendsto
          (fun n=>L (ambientGraph (boundedThinRegion (K (φ n))) planarAmbientTwo (boundedThinLift (K (φ n)) (u (φ n) i)))) atTop (𝓝 (L (v i)))) ∧
        ∀ i,Tendsto (fun n=>massMap planarAmbientTwo.carrier (ambientGraph (boundedThinRegion (K (φ n))) planarAmbientTwo
          (boundedThinLift (K (φ n)) (u (φ n) i)))) atTop (𝓝 (ambientEmbed J planarAmbientTwo (H1Mass J (w i)))) := by
  obtain ⟨u,hO,he,hB,hV⟩:=bounded_thin_actual_pair K β hβ hM hRatio hThin
  obtain ⟨J,c,ψ,hψ,hball,hJA,hB',hHaus⟩:=bounded_thin_solid_subsequence K
  let D:=fun n=>boundedThinRegion (K (ψ n))
  let a (n : ℕ) (i : Fin 2) := boundedThinLift (K (ψ n)) (u (ψ n) i)
  have hDA (n : ℕ) : (D n).carrier⊆planarAmbientTwo.carrier:=bounded_thin_region_ambient _
  have hRadius (n : ℕ) (z : Point 2) (hz : z∈(D n).carrier) : ‖z-c‖≤4 := by
    have h1 : ‖z‖<2:=by simpa [planarAmbientTwo,mem_ball,dist_zero_right] using hDA n hz
    have h2 : ‖c‖<2:=by simpa [planarAmbientTwo,mem_ball,dist_zero_right] using hJA (hball (mem_ball_self (by norm_num)))
    exact (norm_sub_le _ _).trans (by linarith)
  have hOr (n : ℕ) : Orthonormal ℝ (H1Mass (D n)∘a n) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪H1Mass (D n) (a n i),H1Mass (D n) (a n j)⟫_ℝ=_
    rw [show ⟪H1Mass (D n) (a n i),H1Mass (D n) (a n j)⟫_ℝ=_
      from bounded_thin_lift_inner (K (ψ n)) (u (ψ n) i) (u (ψ n) j)]
    exact orthonormal_iff_ite.mp (hO (ψ n)) i j
  obtain ⟨θ,w,v,hθ,hW,hZ,hRest,hWeak,hStrong⟩:=thin_solid_limit_joint_compact planarAmbientTwo D J hDA hJA
    (show 0<(1/256:ℝ) by norm_num) (show 0≤(4:ℝ) by norm_num) hB' hRadius hHaus a
    (Real.sqrt (1+boundedTrialUpper M)) (fun n i=>hB (ψ n) i) hOr (fun i=>(hV i).comp hψ.tendsto_atTop)
  exact ⟨u,J,c,ψ∘θ,w,v,hψ.comp hθ,hO,hB,he,hZ,hW,hJA,hball,fun n=>hB' (θ n),
    hHaus.comp hθ.tendsto_atTop,hRest,hWeak,hStrong⟩
#print axioms bounded_thin_pair_readout
end RobinFull
