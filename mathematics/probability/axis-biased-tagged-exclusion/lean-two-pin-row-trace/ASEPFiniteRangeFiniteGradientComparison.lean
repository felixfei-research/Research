import ASEPFiniteRangeFiniteInvariantWeightedSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeFiniteGradientComparison {H E F:Type*} [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G:H→ₗ[ℝ] E) (T:H→ₗ[ℝ] F) (hker:∀x,G x=0→T x=0):
    ∃C:ℝ,0≤C∧∀x,‖T x‖≤C*‖G x‖:=by
  let K:=LinearMap.range G
  letI : NormedAddCommGroup K:=inferInstanceAs (NormedAddCommGroup (LinearMap.range G))
  letI : NormedSpace ℝ K:=inferInstanceAs (NormedSpace ℝ (LinearMap.range G))
  let R:H→ₗ[ℝ] K:=G.rangeRestrict
  have hR:LinearMap.range R=⊤:=by
    rw [eq_top_iff]
    intro x hx
    obtain ⟨y,hy⟩:=x.property
    exact ⟨y,Subtype.ext hy⟩
  obtain ⟨s,hs⟩:=LinearMap.exists_rightInverse_of_surjective R hR
  have hS(x:K):G (s x)=x.val:=congrArg Subtype.val (LinearMap.congr_fun hs x)
  have hdiff(x:H):G (x-s (R x))=0:=by rw [map_sub,hS];exact sub_self _
  let B:K→L[ℝ] F:=LinearMap.toContinuousLinearMap (T.comp s)
  have hB(x:H):B (R x)=T x:=by
    change T (s (R x))=T x
    have H:=hker (x-s (R x)) (hdiff x)
    rw [map_sub,sub_eq_zero] at H
    exact H.symm
  exact ⟨‖B‖,ContinuousLinearMap.opNorm_nonneg B,fun x=>by rw [←hB];exact B.le_opNorm (R x)⟩

#print axioms asepFiniteRangeFiniteGradientComparison
end
end ASEPTwoPin
