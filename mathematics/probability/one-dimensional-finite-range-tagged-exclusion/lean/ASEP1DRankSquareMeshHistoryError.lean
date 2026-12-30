import ASEP1DRankSquareCoefficientHistoryError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankStepSquare_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s d:NNReal):
    Integrable (fun a=>(actualRankStepSigned S a s d)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM:Measurable (fun a=>actualRankStepSigned S a s d):=(rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))
  apply Integrable.of_bound (hM.pow_const 2).stronglyMeasurable.aestronglyMeasurable ((rankStepBound S)^2)
  apply Eventually.of_forall;intro a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H:=rankStepTest_bound S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))
  exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
theorem actualRankSquareCoefficientIntegral_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>actualRankSquareCoefficientIntegral S p a s t) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  exact Integrable.of_bound (actualRankSquareCoefficientIntegral_measurable S p hp s t hst).stronglyMeasurable.aestronglyMeasurable
    (rankSquareCoefficientBound S p*|(t:ℝ)-(s:ℝ)|) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact actualRankSquareCoefficientIntegral_bound S p hp a s t)
theorem actualRankSquareCoefficientIntegral_meshSum (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal) (n:ℕ):
    ∑i∈Finset.range n,actualRankSquareCoefficientIntegral S p a (rankMeshTime s d i) (rankMeshTime s d (i+1))=
      actualRankSquareCoefficientIntegral S p a s (rankMeshTime s d n):=by
  induction n with
  | zero=>simp [rankMeshTime,actualRankSquareCoefficientIntegral]
  | succ n ih=>rw [Finset.sum_range_succ,ih,actualRankSquareCoefficientIntegral_add S p hp]
theorem actualRankSquareMesh_history_error (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s) (n:ℕ) (hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2):
    |(∫a in B,actualRankSquareMeshSum S s t n a ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,actualRankSquareCoefficientIntegral S p a s t ∂pathLaw S ρ hρ hρ1 p hp)|≤
      ((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)^2*
        (rankSquareTaylorErrorConstant S p+rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(rankMeshWidth s t n:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hd:0<d:=rankMeshWidth_pos s t hst n
  have hs:∀i,s≤τ i:=fun i=>by unfold τ rankMeshTime;exact le_add_of_nonneg_right (zero_le _)
  have hsucc:∀i,τ i≤τ (i+1):=fun i=>by unfold τ;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)
  have he:∀a,actualRankSquareCoefficientIntegral S p a s t=∑i∈Finset.range (n+1),actualRankSquareCoefficientIntegral S p a (τ i) (τ (i+1)):=by
    intro a;symm;rw [actualRankSquareCoefficientIntegral_meshSum S p hp a s d (n+1),rankMeshTime_end s t hst.le n]
  simp_rw [he]
  unfold actualRankSquareMeshSum
  rw [integral_finset_sum _ (fun i _=>(actualRankStepSquare_integrable S ρ hρ hρ1 p hp (τ i) d).integrableOn),
    integral_finset_sum _ (fun i _=>(actualRankSquareCoefficientIntegral_integrable S ρ hρ hρ1 p hp (τ i) (τ (i+1)) (hsucc i)).integrableOn),
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),(d:ℝ)^2*(rankSquareTaylorErrorConstant S p+rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(d:ℝ)):=by
      apply Finset.sum_le_sum
      intro i _
      have hBi:=asepFiniteRangeMarkedPastEventsMono (embeddedSupport S) (hs i) hB
      have H1:=rankStep_square_history_firstOrder S hS ρ hρ hρ1 p hp hpos (τ i) d hd hsmall B hBi
      have H2:=rankSquareCoefficient_history_integral_error S ρ hρ hρ1 p hp hpos (τ i) d hsmall B hBi
      have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
      rw [hstep]
      let A:=∫a in B,(actualRankStepSigned S a (τ i) d)^2 ∂μ
      let C:=∫a in B,(d:ℝ)*actualRankSquareCoefficientAt S p a (τ i) ∂μ
      let E:=∫a in B,actualRankSquareCoefficientIntegral S p a (τ i) (τ i+d) ∂μ
      change |A-E|≤_
      have h1:|A-C|≤rankSquareTaylorErrorConstant S p*(d:ℝ)^2:=H1
      have h2:|E-C|≤(d:ℝ)^2*(rankSquareCoefficientRateConstant S p+rankSquareCoefficientTaylorConstant S p*(d:ℝ)):=H2
      calc
        _=|(A-C)+(-(E-C))|:=by congr 1;ring
        _≤|A-C|+|E-C|:=by rw [←abs_neg (E-C)];exact abs_add_le _ _
        _≤_:=by
          have h:=add_le_add h1 h2
          apply h.trans_eq
          ring
    _=_:=by simp [nsmul_eq_mul,d,mul_assoc]
#print axioms actualRankStepSquare_integrable
#print axioms actualRankSquareCoefficientIntegral_integrable
#print axioms actualRankSquareCoefficientIntegral_meshSum
#print axioms actualRankSquareMesh_history_error
end
end ASEP1D
