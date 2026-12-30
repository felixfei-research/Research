import ASEP1DRelativeBulkCountCrossBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def relativeBulkMeshSum (S:Finset ℤ) (b w:ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),actualRelativeBulkStep S b w a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n)
theorem relativeBulkMeshSum_measurable (S:Finset ℤ) (b w:ℤ) (s t:NNReal) (n:ℕ):Measurable (relativeBulkMeshSum S b w s t n):=
  Finset.measurable_sum _ (fun _ _=>actualRelativeBulkStep_measurable S b w _ _)
theorem relativeBulkMeshSum_range (S:Finset ℤ) (b w:ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    0≤relativeBulkMeshSum S b w s t n a∧relativeBulkMeshSum S b w s t n a≤(n+1:ℕ):=by
  unfold relativeBulkMeshSum actualRelativeBulkStep
  constructor
  · exact Finset.sum_nonneg fun i _=>relativeBulkCountTest_nonneg S b w _ _
  · calc
      _≤∑i∈Finset.range (n+1),(1:ℝ):=Finset.sum_le_sum fun i _=>(le_abs_self _).trans (relativeBulkCountTest_bound S b w _ _)
      _=_:=by simp
theorem relativeBulkMeshSum_secondMoment (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2) (n:ℕ):
    (∫a,(∑i∈Finset.range n,actualRelativeBulkStep S b w a (rankMeshTime s d i) d)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      (n:ℝ)*1*relativeBulkStepMomentBound S p b w d+(n:ℝ)^2*(relativeBulkStepMomentBound S p b w d)^2:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hC:0≤relativeBulkStepMomentBound S p b w d:=add_nonneg (mul_nonneg d.2 (hp w)) (mul_nonneg (relativeBulkTaylorConstant_nonneg S p b w) (sq_nonneg _))
  exact nonnegativeMeshSecondMoment (pathLaw S ρ hρ hρ1 p hp) n (fun i a=>actualRelativeBulkStep S b w a (rankMeshTime s d i) d)
    (fun i=>actualRelativeBulkStep_measurable S b w _ _) 1 (relativeBulkStepMomentBound S p b w d) (by norm_num) hC
    (fun i a=>⟨relativeBulkCountTest_nonneg S b w _ _,(le_abs_self _).trans (relativeBulkCountTest_bound S b w _ _)⟩)
    (fun i _=>actualRelativeBulkStep_mean_bound S hS ρ hρ hρ1 p hp hpos b w hb hw _ d hd hsmall)
    (fun i j hij _=>by
      rw [pow_two]
      exact actualRelativeBulkStep_cross_bound S hS ρ hρ hρ1 p hp hpos b w hb hw _ d _ d (rankMeshTime_separated s d i j hij) hd hd hsmall hsmall)
def relativeBulkValidMeshSum (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  if (8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2 then relativeBulkMeshSum S b w s t n a else 0
theorem relativeBulkValidMeshSum_measurable (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (s t:NNReal) (n:ℕ):
    Measurable (relativeBulkValidMeshSum S p b w s t n):=by
  unfold relativeBulkValidMeshSum;split_ifs
  · exact relativeBulkMeshSum_measurable _ _ _ _ _ _
  · exact measurable_const
theorem relativeBulkValidMeshSum_sq_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (s t:NNReal) (n:ℕ):
    Integrable (fun a=>(relativeBulkValidMeshSum S p b w s t n a)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply Integrable.of_bound ((relativeBulkValidMeshSum_measurable S p b w s t n).pow_const 2).stronglyMeasurable.aestronglyMeasurable (((n+1:ℕ):ℝ)^2)
  apply Eventually.of_forall;intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  unfold relativeBulkValidMeshSum;split_ifs
  · have H:=relativeBulkMeshSum_range S b w s t n a
    exact sq_le_sq' (by linarith [H.1]) H.2
  · simp;positivity
def relativeBulkMeshUniformMoment (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (s t:NNReal):ℝ:=
  ((t:ℝ)-(s:ℝ))*(p w+relativeBulkTaylorConstant S p b w*((t:ℝ)-(s:ℝ)))
theorem relativeBulkMeshWidth_scaledBound (S:Finset ℤ) (p:ℤ→ℝ) (_hp:∀z,0≤p z) (b w:ℤ) (s t:NNReal) (hst:s≤t) (n:ℕ):
    ((n+1:ℕ):ℝ)*relativeBulkStepMomentBound S p b w (rankMeshWidth s t n)≤relativeBulkMeshUniformMoment S p b w s t:=by
  have h1:((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)=(t:ℝ)-(s:ℝ):=by
    have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
    simpa [NNReal.coe_sub hst] using H
  have h2:(rankMeshWidth s t n:ℝ)≤(t:ℝ)-(s:ℝ):=by rw [←NNReal.coe_sub hst];exact NNReal.coe_le_coe.mpr (rankMeshWidth_le s t n)
  have h3:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  unfold relativeBulkStepMomentBound relativeBulkMeshUniformMoment
  calc
    _=(((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ))*(p w+relativeBulkTaylorConstant S p b w*(rankMeshWidth s t n:ℝ)):=by ring
    _≤_:=by rw [h1];gcongr;exact relativeBulkTaylorConstant_nonneg S p b w
theorem relativeBulkValidMeshSum_uniformSquare (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s<t) (n:ℕ):
    (∫a,(relativeBulkValidMeshSum S p b w s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      relativeBulkMeshUniformMoment S p b w s t+(relativeBulkMeshUniformMoment S p b w s t)^2:=by
  let d:=rankMeshWidth s t n
  let C:=relativeBulkMeshUniformMoment S p b w s t
  have hA:0≤relativeBulkStepMomentBound S p b w d:=add_nonneg (mul_nonneg d.2 (hp w)) (mul_nonneg (relativeBulkTaylorConstant_nonneg S p b w) (sq_nonneg _))
  have H:=relativeBulkMeshWidth_scaledBound S p hp b w s t hst.le n
  have hC:0≤C:=(mul_nonneg (by positivity) hA).trans H
  unfold relativeBulkValidMeshSum;split_ifs with hsmall
  · have HB:=relativeBulkMeshSum_secondMoment S hS ρ hρ hρ1 p hp hpos b w hb hw s d (rankMeshWidth_pos s t hst n) hsmall (n+1)
    unfold relativeBulkMeshSum
    apply HB.trans
    change ((n+1:ℕ):ℝ)*1*relativeBulkStepMomentBound S p b w d+((n+1:ℕ):ℝ)^2*(relativeBulkStepMomentBound S p b w d)^2≤C+C^2
    calc
      _=(((n+1:ℕ):ℝ)*relativeBulkStepMomentBound S p b w d)+(((n+1:ℕ):ℝ)*relativeBulkStepMomentBound S p b w d)^2:=by ring
      _≤_:=add_le_add H (sq_le_sq' (by linarith [mul_nonneg (show 0≤((n+1:ℕ):ℝ) by positivity) hA]) H)
  · simp only [zero_pow (by norm_num:2≠0),integral_zero]
    exact add_nonneg hC (sq_nonneg _)
#print axioms relativeBulkMeshSum_measurable
#print axioms relativeBulkMeshSum_range
#print axioms relativeBulkMeshSum_secondMoment
#print axioms relativeBulkValidMeshSum_measurable
#print axioms relativeBulkValidMeshSum_sq_integrable
#print axioms relativeBulkMeshWidth_scaledBound
#print axioms relativeBulkValidMeshSum_uniformSquare
end
end ASEP1D
