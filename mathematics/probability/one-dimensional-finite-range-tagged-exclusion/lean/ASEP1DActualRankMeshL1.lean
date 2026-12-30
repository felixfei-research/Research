import ASEP1DUniformSquareEventuallyL1
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankValidMeshSum_sq_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (n:ℕ):
    Integrable (fun a=>(actualRankValidMeshSum S p s t n a)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  by_cases h:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2
  · simpa only [actualRankValidMeshSum,h,if_true] using actualRankMeshSum_sq_integrable S ρ hρ hρ1 p hp s t n
  · simp only [actualRankValidMeshSum,h,if_false,zero_pow (by norm_num:2≠0),integrable_zero]
theorem actualRankIncrement_meshL1 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    MemLp (fun a=>(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ)) 2 (pathLaw S ρ hρ hρ1 p hp)∧
      Tendsto (fun n=>eLpNorm (actualRankMeshSum S s t n-(fun a=>(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ))) 1 (pathLaw S ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let C:=rankMeshUniformMoment S p s t
  let K:=rankStepBound S*C+C^2
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hC:0≤C:=mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))
    (add_nonneg (rankStepRateBound_nonneg S p hp) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))))
  have hK:0≤K:=add_nonneg (mul_nonneg hm hC) (sq_nonneg _)
  have H:=uniformSquare_eventuallyL1 (pathLaw S ρ hρ hρ1 p hp) (actualRankValidMeshSum S p s t)
    (fun a=>(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ))
    (actualRankValidMeshSum_measurable S p s t) (actualRankValidMeshSum_sq_integrable S ρ hρ hρ1 p hp s t)
    K hK (actualRankValidMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst)
    (actualRankValidMeshSum_eventuallyExact S hS ρ hρ hρ1 p hp hpos s t hst.le)
  refine ⟨H.1,H.2.congr' ?_⟩
  filter_upwards [rankMeshValid_eventually S p hpos s t hst.le] with n hn
  have he:actualRankValidMeshSum S p s t n=actualRankMeshSum S s t n:=funext fun a=>by rw [actualRankValidMeshSum,if_pos hn]
  rw [he]
#print axioms actualRankValidMeshSum_sq_integrable
#print axioms actualRankIncrement_meshL1
end
end ASEP1D
