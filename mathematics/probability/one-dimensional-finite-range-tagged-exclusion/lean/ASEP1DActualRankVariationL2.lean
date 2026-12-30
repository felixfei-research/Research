import ASEP1DActualRankJumpWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankValidAbsMeshSum (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  if (8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2 then actualRankAbsMeshSum S s t n a else 0
def rankValidSquareMeshSum (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  if (8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2 then actualRankSquareMeshSum S s t n a else 0
theorem actualRankAbsMeshSum_measurable (S:Finset ℤ) (s t:NNReal) (n:ℕ):Measurable (actualRankAbsMeshSum S s t n):=
  Finset.measurable_sum _ (fun i _=>actualRankStepAbs_measurable S _ _)
theorem actualRankSquareMeshSum_measurable (S:Finset ℤ) (s t:NNReal) (n:ℕ):Measurable (actualRankSquareMeshSum S s t n):=by
  unfold actualRankSquareMeshSum
  apply Finset.measurable_sum;intro i _
  exact (((rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))):Measurable (fun a=>actualRankStepSigned S a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n))).pow_const 2
theorem rankValidAbsMeshSum_measurable (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ):Measurable (rankValidAbsMeshSum S p s t n):=by
  unfold rankValidAbsMeshSum;split_ifs
  · exact actualRankAbsMeshSum_measurable S s t n
  · exact measurable_const
theorem rankValidSquareMeshSum_measurable (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ):Measurable (rankValidSquareMeshSum S p s t n):=by
  unfold rankValidSquareMeshSum;split_ifs
  · exact actualRankSquareMeshSum_measurable S s t n
  · exact measurable_const
theorem rankValidAbsMeshSum_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    0≤rankValidAbsMeshSum S p s t n a:=by
  unfold rankValidAbsMeshSum actualRankAbsMeshSum;split_ifs
  · exact Finset.sum_nonneg fun _ _=>abs_nonneg _
  · exact le_rfl
theorem rankValidSquareMeshSum_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    0≤rankValidSquareMeshSum S p s t n a:=by
  unfold rankValidSquareMeshSum actualRankSquareMeshSum;split_ifs
  · exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  · exact le_rfl
theorem rankValidSquareMeshSum_bound (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    rankValidSquareMeshSum S p s t n a≤rankStepBound S*rankValidAbsMeshSum S p s t n a:=by
  unfold rankValidSquareMeshSum rankValidAbsMeshSum actualRankSquareMeshSum actualRankAbsMeshSum
  split_ifs
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i _
    let z:=rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) i))
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime s (rankMeshWidth s t n) i+rankMeshWidth s t n))
    change z^2≤rankStepBound S*|z|
    rw [←sq_abs z,pow_two]
    exact mul_le_mul_of_nonneg_right (rankStepTest_bound S _ _) (abs_nonneg _)
  · simp
theorem rankValidAbsMeshSum_bound (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    rankValidAbsMeshSum S p s t n a≤((n+1:ℕ):ℝ)*rankStepBound S:=by
  unfold rankValidAbsMeshSum actualRankAbsMeshSum;split_ifs
  · calc
      _≤∑i∈Finset.range (n+1),rankStepBound S:=Finset.sum_le_sum fun _ _=>rankStepTest_bound S _ _
      _=_:=by simp [nsmul_eq_mul]
  · exact mul_nonneg (by positivity) ((abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default))
theorem rankValidAbsMeshSum_sq_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (n:ℕ):
    Integrable (fun a=>(rankValidAbsMeshSum S p s t n a)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply Integrable.of_bound ((rankValidAbsMeshSum_measurable S p s t n).pow_const 2).stronglyMeasurable.aestronglyMeasurable ((((n+1:ℕ):ℝ)*rankStepBound S)^2)
  apply Eventually.of_forall;intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:=rankValidAbsMeshSum_bound S p s t n a
  exact sq_le_sq' (by linarith [rankValidAbsMeshSum_nonneg S p s t n a]) H
theorem rankValidAbsMeshSum_uniformSquare (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (n:ℕ):
    (∫a,(rankValidAbsMeshSum S p s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      rankStepBound S*rankMeshUniformMoment S p s t+(rankMeshUniformMoment S p s t)^2:=by
  let d:=rankMeshWidth s t n
  let C:=rankMeshUniformMoment S p s t
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hA:0≤rankStepMomentBound S p d:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  have H:=rankMeshWidth_scaledBound S p hp s t hst.le n
  have hC:0≤C:=(mul_nonneg (by positivity) hA).trans H
  by_cases hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2
  · simp only [rankValidAbsMeshSum,hsmall,if_true,actualRankAbsMeshSum]
    have HB:=actualRankStepAbs_mesh_secondMoment S ρ hρ hρ1 p hp hpos s d (rankMeshWidth_pos s t hst n) hsmall (n+1)
    apply HB.trans
    calc
      _=rankStepBound S*(((n+1:ℕ):ℝ)*rankStepMomentBound S p d)+(((n+1:ℕ):ℝ)*rankStepMomentBound S p d)^2:=by ring
      _≤_:=add_le_add (mul_le_mul_of_nonneg_left H hm) (sq_le_sq' (by linarith [mul_nonneg (show 0≤((n+1:ℕ):ℝ) by positivity) hA]) H)
  · simp only [rankValidAbsMeshSum,hsmall,if_false,zero_pow (by norm_num:2≠0),integral_zero]
    exact add_nonneg (mul_nonneg hm hC) (sq_nonneg _)
theorem actualRankVariation_L2 (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t):
    MemLp (fun a=>(actualRankJumpWeight S a s t abs:ℝ)) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let K:=rankStepBound S*rankMeshUniformMoment S p s t+(rankMeshUniformMoment S p s t)^2
  have hK:0≤K:=(integral_nonneg fun a=>sq_nonneg (rankValidAbsMeshSum S p s t 0 a)).trans (rankValidAbsMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst 0)
  have he:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,rankValidAbsMeshSum S p s t n a=(actualRankJumpWeight S a s t abs:ℝ):=by
    filter_upwards [actualRankJumpWeight_mesh_eventuallyExact S hS ρ hρ hρ1 p hp s t hst.le] with a ha
    filter_upwards [ha,rankMeshValid_eventually S p hpos s t hst.le] with n hn hs
    rw [rankValidAbsMeshSum,if_pos hs]
    exact hn.1
  exact (uniformSquare_eventuallyL1 (pathLaw S ρ hρ hρ1 p hp) (rankValidAbsMeshSum S p s t) _
    (rankValidAbsMeshSum_measurable S p s t) (rankValidAbsMeshSum_sq_integrable S ρ hρ hρ1 p hp s t) K hK
    (rankValidAbsMeshSum_uniformSquare S ρ hρ hρ1 p hp hpos s t hst) he).1
#print axioms actualRankAbsMeshSum_measurable
#print axioms actualRankSquareMeshSum_measurable
#print axioms rankValidAbsMeshSum_measurable
#print axioms rankValidSquareMeshSum_measurable
#print axioms rankValidAbsMeshSum_nonneg
#print axioms rankValidSquareMeshSum_nonneg
#print axioms rankValidSquareMeshSum_bound
#print axioms rankValidAbsMeshSum_bound
#print axioms rankValidAbsMeshSum_sq_integrable
#print axioms rankValidAbsMeshSum_uniformSquare
#print axioms actualRankVariation_L2
end
end ASEP1D
