import ASEP1DGenericEventuallyFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem rankValidAbsMeshSum_uniformFourth (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (n:ℕ):
    (∫a,(1+rankValidAbsMeshSum S p s t n a)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      Real.exp (fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s t):=by
  let d:=rankMeshWidth s t n
  let C:=rankMeshUniformMoment S p s t
  let K:=fourthLinearConstant (rankStepBound S)
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hK:0≤K:=by unfold K fourthLinearConstant;positivity
  have hA:0≤rankStepMomentBound S p d:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  have H:=rankMeshWidth_scaledBound S p hp s t hst.le n
  have hC:0≤C:=(mul_nonneg (by positivity) hA).trans H
  by_cases hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2
  · simp only [rankValidAbsMeshSum,hsmall,if_true,actualRankAbsMeshSum]
    have HB:=rankStepVariationMesh_fourthExpBound S ρ hρ hρ1 p hp hpos s d (rankMeshWidth_pos s t hst n) hsmall (n+1)
    change (∫a,(1+rankStepVariationMesh S s d (n+1) a)^4∂pathLaw S ρ hρ hρ1 p hp)≤Real.exp (K*C)
    exact HB.trans (Real.exp_le_exp.mpr (by rw [mul_comm ((n+1:ℕ):ℝ) K,mul_assoc];exact mul_le_mul_of_nonneg_left H hK))
  · simp only [rankValidAbsMeshSum,hsmall,if_false,add_zero,one_pow,integral_const,measureReal_univ_eq_one,one_smul]
    exact Real.one_le_exp (mul_nonneg hK hC)
theorem actualRankVariation_fourthExpBound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    Integrable (fun a=>(1+(actualRankJumpWeight S a s t abs:ℝ))^4) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a,(1+(actualRankJumpWeight S a s t abs:ℝ))^4∂pathLaw S ρ hρ hρ1 p hp)≤
      Real.exp (fourthLinearConstant (rankStepBound S)*rankMeshUniformMoment S p s t):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have he:∀ᵐa∂μ,∀ᶠn:ℕ in atTop,rankValidAbsMeshSum S p s t n a=(actualRankJumpWeight S a s t abs:ℝ):=by
    filter_upwards [actualRankJumpWeight_mesh_eventuallyExact S hS ρ hρ hρ1 p hp s t hst.le] with a ha
    filter_upwards [ha,rankMeshValid_eventually S p hpos s t hst.le] with n hn hs
    rw [rankValidAbsMeshSum,if_pos hs]
    exact hn.1
  have hI(n:ℕ):Integrable (fun a=>(1+rankValidAbsMeshSum S p s t n a)^4) μ:=by
    apply Integrable.of_bound ((measurable_const.add (rankValidAbsMeshSum_measurable S p s t n)).pow_const 4).aestronglyMeasurable ((1+((n+1:ℕ):ℝ)*rankStepBound S)^4)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by linarith [rankValidAbsMeshSum_nonneg S p s t n a]) (add_le_add_left (rankValidAbsMeshSum_bound S p s t n a) _) 4
  exact eventuallyFourth_bound μ _ _ (rankValidAbsMeshSum_measurable S p s t) hI _ (Real.exp_nonneg _) (rankValidAbsMeshSum_uniformFourth S ρ hρ hρ1 p hp hpos s t hst) he
#print axioms rankValidAbsMeshSum_uniformFourth
#print axioms actualRankVariation_fourthExpBound
end
end ASEP1D
