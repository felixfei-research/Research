import ASEP1DRankDriftHistoryError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankStepSigned_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s d:NNReal):
    Integrable (fun a=>actualRankStepSigned S a s d) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM:Measurable (fun a=>actualRankStepSigned S a s d):=(rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))
  exact Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable (rankStepBound S) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact rankStepTest_bound S _ _)
theorem actualRankDriftIntegral_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>actualRankDriftIntegral S p a s t) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  exact Integrable.of_bound (actualRankDriftIntegral_measurable S p hp s t hst).stronglyMeasurable.aestronglyMeasurable
    (rankDriftBound S p*|(t:ℝ)-(s:ℝ)|) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact actualRankDriftIntegral_bound S p hp a s t)
theorem actualRankDriftIntegral_meshSum (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal) (n:ℕ):
    ∑i∈Finset.range n,actualRankDriftIntegral S p a (rankMeshTime s d i) (rankMeshTime s d (i+1))=
      actualRankDriftIntegral S p a s (rankMeshTime s d n):=by
  induction n with
  | zero=>simp [rankMeshTime,actualRankDriftIntegral]
  | succ n ih=>rw [Finset.sum_range_succ,ih,actualRankDriftIntegral_add S p hp]
theorem actualRankMesh_history_error (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s) (n:ℕ) (hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2):
    |(∫a in B,actualRankMeshSum S s t n a ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,actualRankDriftIntegral S p a s t ∂pathLaw S ρ hρ hρ1 p hp)|≤
      ((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)^2*
        (rankTaylorErrorConstant S p+rankDriftRateConstant S p+rankDriftTaylorConstant S p*(rankMeshWidth s t n:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hd:0<d:=rankMeshWidth_pos s t hst n
  have hs:∀i,s≤τ i:=fun i=>by unfold τ rankMeshTime;exact le_add_of_nonneg_right (zero_le _)
  have hsucc:∀i,τ i≤τ (i+1):=fun i=>by unfold τ;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)
  have he:∀a,actualRankDriftIntegral S p a s t=∑i∈Finset.range (n+1),actualRankDriftIntegral S p a (τ i) (τ (i+1)):=by
    intro a;symm;rw [actualRankDriftIntegral_meshSum S p hp a s d (n+1),rankMeshTime_end s t hst.le n]
  simp_rw [he]
  unfold actualRankMeshSum
  rw [integral_finset_sum _ (fun i _=>(actualRankStepSigned_integrable S ρ hρ hρ1 p hp (τ i) d).integrableOn),
    integral_finset_sum _ (fun i _=>(actualRankDriftIntegral_integrable S ρ hρ hρ1 p hp (τ i) (τ (i+1)) (hsucc i)).integrableOn),
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),(d:ℝ)^2*(rankTaylorErrorConstant S p+rankDriftRateConstant S p+rankDriftTaylorConstant S p*(d:ℝ)):=by
      apply Finset.sum_le_sum
      intro i _
      have hBi:=asepFiniteRangeMarkedPastEventsMono (embeddedSupport S) (hs i) hB
      have H1:=rankStep_history_firstOrder S hS ρ hρ hρ1 p hp hpos (τ i) d hd hsmall B hBi
      have H2:=rankDrift_history_integral_error S ρ hρ hρ1 p hp hpos (τ i) d hsmall B hBi
      have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
      rw [hstep]
      let A:=∫a in B,actualRankStepSigned S a (τ i) d ∂μ
      let C:=∫a in B,(d:ℝ)*actualRankDriftAt S p a (τ i) ∂μ
      let E:=∫a in B,actualRankDriftIntegral S p a (τ i) (τ i+d) ∂μ
      change |A-E|≤_
      have h1:|A-C|≤rankTaylorErrorConstant S p*(d:ℝ)^2:=H1
      have h2:|E-C|≤(d:ℝ)^2*(rankDriftRateConstant S p+rankDriftTaylorConstant S p*(d:ℝ)):=H2
      calc
        _=|(A-C)+(-(E-C))|:=by congr 1;ring
        _≤|A-C|+|E-C|:=by rw [←abs_neg (E-C)];exact abs_add_le _ _
        _≤_:=by
          have h:=add_le_add h1 h2
          apply h.trans_eq
          ring
    _=_:=by simp [nsmul_eq_mul,d,mul_assoc]
#print axioms actualRankStepSigned_integrable
#print axioms actualRankDriftIntegral_integrable
#print axioms actualRankDriftIntegral_meshSum
#print axioms actualRankMesh_history_error
end
end ASEP1D
