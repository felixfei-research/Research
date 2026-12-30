import ASEP1DActualRankVariationL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankValidSquareMeshSum_sq_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (n:ℕ):
    Integrable (fun a=>(rankValidSquareMeshSum S p s t n a)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  apply Integrable.of_bound ((rankValidSquareMeshSum_measurable S p s t n).pow_const 2).stronglyMeasurable.aestronglyMeasurable ((rankStepBound S*(((n+1:ℕ):ℝ)*rankStepBound S))^2)
  apply Eventually.of_forall;intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:rankValidSquareMeshSum S p s t n a≤rankStepBound S*(((n+1:ℕ):ℝ)*rankStepBound S):=
    (rankValidSquareMeshSum_bound S p s t n a).trans (mul_le_mul_of_nonneg_left (rankValidAbsMeshSum_bound S p s t n a) hm)
  exact sq_le_sq' (by linarith [rankValidSquareMeshSum_nonneg S p s t n a]) H
theorem rankValidSquareMeshSum_uniformSquare (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (n:ℕ):
    (∫a,(rankValidSquareMeshSum S p s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      (rankStepBound S)^2*(rankStepBound S*rankMeshUniformMoment S p s t+(rankMeshUniformMoment S p s t)^2):=by
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have H:(∫a,(rankValidSquareMeshSum S p s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
    ∫a,(rankStepBound S)^2*(rankValidAbsMeshSum S p s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp:=by
    apply integral_mono (rankValidSquareMeshSum_sq_integrable S ρ hρ hρ1 p hp s t n)
      ((rankValidAbsMeshSum_sq_integrable S ρ hρ hρ1 p hp s t n).const_mul _)
    intro a
    change (rankValidSquareMeshSum S p s t n a)^2 ≤ (rankStepBound S)^2*(rankValidAbsMeshSum S p s t n a)^2
    rw [←mul_pow]
    exact sq_le_sq' (by linarith [rankValidSquareMeshSum_nonneg S p s t n a,mul_nonneg hm (rankValidAbsMeshSum_nonneg S p s t n a)]) (rankValidSquareMeshSum_bound S p s t n a)
  rw [integral_const_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (rankValidAbsMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst n) (sq_nonneg _))
theorem actualRankJumpSquare_meshL1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    MemLp (fun a=>(actualRankJumpWeight S a s t (fun x=>x^2):ℝ)) 2 (pathLaw S ρ hρ hρ1 p hp)∧
    Tendsto (fun n=>eLpNorm (actualRankSquareMeshSum S s t n-(fun a=>(actualRankJumpWeight S a s t (fun x=>x^2):ℝ))) 1
      (pathLaw S ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let K:=(rankStepBound S)^2*(rankStepBound S*rankMeshUniformMoment S p s t+(rankMeshUniformMoment S p s t)^2)
  have hK:0≤K:=(integral_nonneg fun a=>sq_nonneg (rankValidSquareMeshSum S p s t 0 a)).trans (rankValidSquareMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst 0)
  have he:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,rankValidSquareMeshSum S p s t n a=(actualRankJumpWeight S a s t (fun x=>x^2):ℝ):=by
    filter_upwards [actualRankJumpWeight_mesh_eventuallyExact S hS ρ hρ hρ1 p hp s t hst.le] with a ha
    filter_upwards [ha,rankMeshValid_eventually S p hpos s t hst.le] with n hn hs
    rw [rankValidSquareMeshSum,if_pos hs]
    exact hn.2
  have H:=uniformSquare_eventuallyL1 (pathLaw S ρ hρ hρ1 p hp) (rankValidSquareMeshSum S p s t) _
    (rankValidSquareMeshSum_measurable S p s t) (rankValidSquareMeshSum_sq_integrable S ρ hρ hρ1 p hp s t) K hK
    (rankValidSquareMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst) he
  refine ⟨H.1,H.2.congr' ?_⟩
  filter_upwards [rankMeshValid_eventually S p hpos s t hst.le] with n hn
  have he:rankValidSquareMeshSum S p s t n=actualRankSquareMeshSum S s t n:=funext fun a=>by rw [rankValidSquareMeshSum,if_pos hn]
  rw [he]
#print axioms rankValidSquareMeshSum_sq_integrable
#print axioms rankValidSquareMeshSum_uniformSquare
#print axioms actualRankJumpSquare_meshL1
end
end ASEP1D
