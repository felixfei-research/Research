import ASEPFiniteRangeGeneratingSupportMarkedFCLTCovarianceData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeFiniteGradientSector {H E F:Type*} [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G:H→ₗ[ℝ] E) (B:H→ₗ[ℝ] H→ₗ[ℝ] F)
    (hleft:∀x y,G x=0→B x y=0) (hright:∀x y,G y=0→B x y=0):
    ∃C:ℝ,0≤C∧∀x y,‖B x y‖≤C*‖G x‖*‖G y‖:=by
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
  have hdiff(x:H):G (x - s (R x))=0:=by rw [map_sub,hS];exact sub_self _
  let B0:K→ₗ[ℝ] K→ₗ[ℝ] F:=(B.comp s).compl₂ s
  let B1:K→ₗ[ℝ] K→L[ℝ] F:=LinearMap.toContinuousLinearMap.toLinearMap.comp B0
  let T:K→L[ℝ] K→L[ℝ] F:=LinearMap.toContinuousLinearMap B1
  have hT(x y:H):T (R x) (R y)=B x y:=by
    change B (s (R x)) (s (R y))=B x y
    have h₁:=hleft (x - s (R x)) y (hdiff x)
    have h₂:=hright (s (R x)) (y - s (R y)) (hdiff y)
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h₁
    rw [map_sub,sub_eq_zero] at h₂
    rw [←h₂,←h₁]
  refine ⟨‖T‖,ContinuousLinearMap.opNorm_nonneg T,fun x y=>?_⟩
  rw [←hT]
  exact (T (R x)).le_opNorm (R y) |>.trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm (R x)) (norm_nonneg _))

#print axioms asepFiniteRangeFiniteGradientSector
end
end ASEPTwoPin
