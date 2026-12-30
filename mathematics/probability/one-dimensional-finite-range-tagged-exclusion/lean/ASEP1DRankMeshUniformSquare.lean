import ASEP1DRankExactMeshLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankMeshUniformMoment (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal):ℝ:=
  ((t:ℝ)-(s:ℝ))*(rankStepRateBound S p+rankTaylorErrorConstant S p*((t:ℝ)-(s:ℝ)))
theorem rankMeshWidth_scaledBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s t:NNReal) (hst:s≤t) (n:ℕ):
    ((n+1:ℕ):ℝ)*rankStepMomentBound S p (rankMeshWidth s t n)≤rankMeshUniformMoment S p s t:=by
  have h1:((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)=(t:ℝ)-(s:ℝ):=by
    have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
    simpa [NNReal.coe_sub hst] using H
  have h2:(rankMeshWidth s t n:ℝ)≤(t:ℝ)-(s:ℝ):=by
    rw [←NNReal.coe_sub hst];exact NNReal.coe_le_coe.mpr (rankMeshWidth_le s t n)
  have h3:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  unfold rankStepMomentBound rankMeshUniformMoment
  calc
    _=(((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ))*
      (rankStepRateBound S p+rankTaylorErrorConstant S p*(rankMeshWidth s t n:ℝ)):=by ring
    _≤_:=by rw [h1];gcongr;exact rankTaylorErrorConstant_nonneg S p
def actualRankValidMeshSum (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  if (8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2 then actualRankMeshSum S s t n a else 0
theorem actualRankValidMeshSum_measurable (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ):Measurable (actualRankValidMeshSum S p s t n):=by
  unfold actualRankValidMeshSum
  by_cases h:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2
  · simp only [h,if_true];exact actualRankMeshSum_measurable S s t n
  · simp only [h,if_false];exact measurable_const
theorem rankMeshValid_eventually (S:Finset ℤ) (p:ℤ→ℝ) (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t):
    ∀ᶠn:ℕ in atTop,(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2:=by
  have hc:0<8*(∑z∈S,p z):=mul_pos (by norm_num) hpos
  filter_upwards [rankMeshWidth_small s t hst ((1/2)/(8*(∑z∈S,p z))) (div_pos (by norm_num) hc)] with n hn
  exact (mul_comm (8*∑z∈S,p z) (rankMeshWidth s t n:ℝ) ▸ (lt_div_iff₀ hc).mp hn).le
theorem actualRankValidMeshSum_eventuallyExact (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s≤t):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      actualRankValidMeshSum S p s t n a=(actualOrderRank S a t-actualOrderRank S a s:ℤ):=by
  filter_upwards [actualRankMeshSum_eventuallyExact S hS ρ hρ hρ1 p hp s t hst] with a ha
  filter_upwards [ha,rankMeshValid_eventually S p hpos s t hst] with n hn hsmall
  rw [actualRankValidMeshSum,if_pos hsmall]
  exact hn
theorem actualRankMeshSum_sq_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (n:ℕ):
    Integrable (fun a=>(actualRankMeshSum S s t n a)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  apply Integrable.of_bound ((actualRankMeshSum_measurable S s t n).pow_const 2).stronglyMeasurable.aestronglyMeasurable ((((n+1:ℕ):ℝ)*rankStepBound S)^2)
  apply Eventually.of_forall
  intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:|actualRankMeshSum S s t n a|≤((n+1:ℕ):ℝ)*rankStepBound S:=by
    unfold actualRankMeshSum actualRankStepSigned
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑i∈Finset.range (n+1),rankStepBound S:=Finset.sum_le_sum fun _ _=>rankStepTest_bound S _ _
      _=_:=by simp [nsmul_eq_mul]
  exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
theorem actualRankValidMeshSum_uniformSquare (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (n:ℕ):
    (∫a,(actualRankValidMeshSum S p s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      rankStepBound S*rankMeshUniformMoment S p s t+(rankMeshUniformMoment S p s t)^2:=by
  let d:=rankMeshWidth s t n
  let C:=rankMeshUniformMoment S p s t
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hA:0≤rankStepMomentBound S p d:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  have H:=rankMeshWidth_scaledBound S p hp s t hst.le n
  have hC:0≤C:=(mul_nonneg (by positivity) hA).trans H
  by_cases hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2
  · simp only [actualRankValidMeshSum,hsmall,if_true]
    have hI:=actualRankMeshSum_sq_integrable S ρ hρ hρ1 p hp s t n
    haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
    have hJ:Integrable (fun a=>(∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s d i) d)^2) (pathLaw S ρ hρ hρ1 p hp):=by
      have hmeas:Measurable (fun a=>∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s d i) d):=Finset.measurable_sum _ (fun i _=>actualRankStepAbs_measurable S _ _)
      apply Integrable.of_bound (hmeas.pow_const 2).stronglyMeasurable.aestronglyMeasurable ((((n+1:ℕ):ℝ)*rankStepBound S)^2)
      apply Eventually.of_forall
      intro a;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have H0:0≤∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s d i) d:=Finset.sum_nonneg fun _ _=>abs_nonneg _
      have H1:(∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s d i) d)≤((n+1:ℕ):ℝ)*rankStepBound S:=by
        calc
          _≤∑i∈Finset.range (n+1),rankStepBound S:=Finset.sum_le_sum fun _ _=>rankStepTest_bound S _ _
          _=_:=by simp [nsmul_eq_mul]
      exact sq_le_sq' (by linarith [mul_nonneg (show 0≤((n+1:ℕ):ℝ) by positivity) hm]) H1
    have hle:(∫a,(actualRankMeshSum S s t n a)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      ∫a,(∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s d i) d)^2 ∂pathLaw S ρ hρ hρ1 p hp:=by
      apply integral_mono hI hJ
      intro a
      have H0:|actualRankMeshSum S s t n a|≤∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s d i) d:=Finset.abs_sum_le_sum_abs _ _
      exact sq_le_sq' ((neg_le_neg H0).trans (neg_abs_le _)) ((le_abs_self _).trans H0)
    have HB:=actualRankStepAbs_mesh_secondMoment S ρ hρ hρ1 p hp hpos s d (rankMeshWidth_pos s t hst n) hsmall (n+1)
    apply hle.trans (HB.trans _)
    change ((n+1:ℕ):ℝ)*rankStepBound S*rankStepMomentBound S p d+((n+1:ℕ):ℝ)^2*(rankStepMomentBound S p d)^2≤rankStepBound S*C+C^2
    calc
      _=rankStepBound S*(((n+1:ℕ):ℝ)*rankStepMomentBound S p d)+(((n+1:ℕ):ℝ)*rankStepMomentBound S p d)^2:=by ring
      _≤_:=add_le_add (mul_le_mul_of_nonneg_left H hm) (sq_le_sq' (by linarith [mul_nonneg (show 0≤((n+1:ℕ):ℝ) by positivity) hA]) H)
  · simp only [actualRankValidMeshSum,hsmall,if_false,zero_pow (by norm_num:2≠0),integral_zero]
    exact add_nonneg (mul_nonneg hm hC) (sq_nonneg _)
#print axioms rankMeshWidth_scaledBound
#print axioms actualRankValidMeshSum_measurable
#print axioms rankMeshValid_eventually
#print axioms actualRankValidMeshSum_eventuallyExact
#print axioms actualRankMeshSum_sq_integrable
#print axioms actualRankValidMeshSum_uniformSquare
end
end ASEP1D
