import LyonsGram
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace LyonsTransport

theorem paired_transform {Ω Θ I : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : I → L2 Ω μ) (v : I → L2 Θ ν)
    (h : ∀ a b, ⟪u a,u b⟫_ℂ = ⟪v a,v b⟫_ℂ)
    (e : I) (hu : u e = Lp.const 2 μ (1:ℂ)) (hv : v e = Lp.const 2 ν (1:ℂ))
    (D : Set ℂ) (ho : IsOpen D) (hc : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (F : ℂ → L2 Ω μ) (hF : AnalyticOnNhd ℂ F D)
    (f : Ω → ℂ → ℂ) (g : Θ → ℂ → ℂ)
    (hf : ∀ x ∈ D, (fun ω => F x ω) =ᵐ[μ] fun ω => f ω x)
    (hg : ∀ᵐ ω ∂ν, AnalyticOnNhd ℂ (g ω) D)
    (r : ℝ≥0) (hr : 0 < r)
    (p : ℕ → closedPair u v)
    (hp : Summable fun n => ‖p n‖*(r:ℝ)^n)
    (hseed : ∀ x ∈ Metric.ball 0 (r:ℝ), HasSum (fun n => x^n • (p n).val.1) (F x))
    (hTaylor : ∀ᵐ ω ∂ν, ∀ x ∈ Metric.ball 0 (r:ℝ),
      g ω x = ∑' n, (p n).val.2 ω*x^n) :
    ∀ x ∈ D, (∫ ω, f ω x ∂μ) = ∫ ω, g ω x ∂ν := by
  let J := pairFst u v h
  let S := LinearMap.range J.toLinearMap
  letI : CompleteSpace (closedPair u v) :=
    (pairedSpan u v).isClosed_topologicalClosure.completeSpace_coe
  have hs : IsClosed (S : Set (L2 Ω μ)) := J.isometry.isClosedEmbedding.isClosed_range
  letI : CompleteSpace S := hs.completeSpace_coe
  let A := pairFstEquiv u v h
  let π := S.orthogonalProjection
  let i : S →ₗᵢ[ℂ] L2 Ω μ := S.subtypeₗᵢ
  let j : S →ₗᵢ[ℂ] L2 Θ ν := (pairSnd u v h).comp A.symm.toLinearIsometry
  let p' := fun n => A (p n)
  have hi (n : ℕ) : i (p' n) = (p n).val.1 := rfl
  have hj (n : ℕ) : j (p' n) = (p n).val.2 := by
    change (A.symm (A (p n))).val.2 = _
    rw [A.symm_apply_apply]
  have hsmall : ∀ x ∈ Metric.ball 0 (r:ℝ), HasSum (fun n => x^n • p' n) (π (F x)) := by
    intro x hx
    have HH := π.hasSum (hseed x hx)
    convert HH using 1
    funext n
    simp only [map_smul, ← hi n]
    congr 1
    exact (Submodule.orthogonalProjection_mem_subspace_eq_self (p' n)).symm
  have hsmall' : ∀ x ∈ Metric.ball 0 (r:ℝ), i (π (F x)) = F x := by
    intro x hx
    have HH := i.toContinuousLinearMap.hasSum (hsmall x hx)
    exact HH.unique (by simpa only [ContinuousLinearMap.coe_coe,map_smul,hi] using hseed x hx)
  have hπF : AnalyticOnNhd ℂ (fun x => π (F x)) D := fun x hx =>
    (π.analyticAt (F x)).comp (hF x hx)
  have hIF : AnalyticOnNhd ℂ (fun x => i (π (F x))) D := fun x hx =>
    (i.toContinuousLinearMap.analyticAt _).comp (hπF x hx)
  letI := NormedField.nhdsNE_neBot (0:ℂ)
  have hball : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ∈ Metric.ball (0:ℂ) (r:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by exact_mod_cast hr))
  have he := hIF.eqOn_of_preconnected_of_frequently_eq hF hc h0
    (hball.mono (fun x hx => hsmall' x hx)).frequently
  let c : closedPair u v := ⟨(u e,v e),
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self e))⟩
  exact transform_expectations i j (A c) hu (by
      change (A.symm (A c)).val.2 = _
      rw [A.symm_apply_apply]; exact hv)
    D ho hc (π ∘ F) hπF f g (fun x hx => by simpa [he hx] using hf x hx) hg
      r hr h0 p' (by
      dsimp only [p']; simp_rw [A.norm_map]; exact hp) hsmall (by simpa only [hj] using hTaylor)
#print axioms paired_transform
