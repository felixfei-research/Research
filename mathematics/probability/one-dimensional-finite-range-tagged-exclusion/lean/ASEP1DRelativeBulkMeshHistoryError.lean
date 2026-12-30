import ASEP1DActualRelativeBulkCountL1
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRelativeBulkStep_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (s d:NNReal):
    Integrable (fun a=>actualRelativeBulkStep S b w a s d) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hM:Measurable (fun a=>actualRelativeBulkStep S b w a s d):=actualRelativeBulkStep_measurable S b w s d
  exact Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact relativeBulkCountTest_bound S b w _ _)
theorem actualRelativeBulkRateIntegral_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (b w:ℤ) (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>actualRelativeBulkRateIntegral S p b w a s t) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  exact Integrable.of_bound (actualRelativeBulkRateIntegral_measurable S p hp b w s t hst).stronglyMeasurable.aestronglyMeasurable
    (p w*|(t:ℝ)-(s:ℝ)|) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact actualRelativeBulkRateIntegral_bound S p hp b w a s t)
theorem actualRelativeBulkRateIntegral_meshSum (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal) (n:ℕ):
    ∑i∈Finset.range n,actualRelativeBulkRateIntegral S p b w a (rankMeshTime s d i) (rankMeshTime s d (i+1))=
      actualRelativeBulkRateIntegral S p b w a s (rankMeshTime s d n):=by
  induction n with
  | zero=>simp [rankMeshTime,actualRelativeBulkRateIntegral]
  | succ n ih=>rw [Finset.sum_range_succ,ih,actualRelativeBulkRateIntegral_add S p hp b w]
theorem actualRelativeBulkMesh_history_error (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s<t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s) (n:ℕ) (hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2):
    |(∫a in B,relativeBulkMeshSum S b w s t n a ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,actualRelativeBulkRateIntegral S p b w a s t ∂pathLaw S ρ hρ hρ1 p hp)|≤
      ((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)^2*
        (relativeBulkTaylorConstant S p b w+relativeBulkRateRateConstant S p b w+relativeBulkRateTaylorConstant S p b w*(rankMeshWidth s t n:ℝ)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have hd:0<d:=rankMeshWidth_pos s t hst n
  have hs:∀i,s≤τ i:=fun i=>by unfold τ rankMeshTime;exact le_add_of_nonneg_right (zero_le _)
  have hsucc:∀i,τ i≤τ (i+1):=fun i=>by unfold τ;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)
  have he:∀a,actualRelativeBulkRateIntegral S p b w a s t=∑i∈Finset.range (n+1),actualRelativeBulkRateIntegral S p b w a (τ i) (τ (i+1)):=by
    intro a;symm;rw [actualRelativeBulkRateIntegral_meshSum S p hp b w a s d (n+1),rankMeshTime_end s t hst.le n]
  simp_rw [he]
  unfold relativeBulkMeshSum
  rw [integral_finset_sum _ (fun i _=>(actualRelativeBulkStep_integrable S ρ hρ hρ1 p hp b w (τ i) d).integrableOn),
    integral_finset_sum _ (fun i _=>(actualRelativeBulkRateIntegral_integrable S ρ hρ hρ1 p hp b w (τ i) (τ (i+1)) (hsucc i)).integrableOn),
    ←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),(d:ℝ)^2*(relativeBulkTaylorConstant S p b w+relativeBulkRateRateConstant S p b w+relativeBulkRateTaylorConstant S p b w*(d:ℝ)):=by
      apply Finset.sum_le_sum
      intro i _
      have hBi:=asepFiniteRangeMarkedPastEventsMono (embeddedSupport S) (hs i) hB
      have H1:=relativeBulkCount_history_firstOrder S hS ρ hρ hρ1 p hp hpos b w hb hw (τ i) d hd hsmall B hBi
      have H2:=relativeBulkRate_history_integral_error S ρ hρ hρ1 p hp b w hpos (τ i) d hsmall B hBi
      have hstep:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
      rw [hstep]
      let A:=∫a in B,actualRelativeBulkStep S b w a (τ i) d ∂μ
      let C:=∫a in B,(d:ℝ)*actualRelativeBulkRateAt S p b w a (τ i) ∂μ
      let E:=∫a in B,actualRelativeBulkRateIntegral S p b w a (τ i) (τ i+d) ∂μ
      change |A-E|≤_
      have h1:|A-C|≤relativeBulkTaylorConstant S p b w*(d:ℝ)^2:=H1
      have h2:|E-C|≤(d:ℝ)^2*(relativeBulkRateRateConstant S p b w+relativeBulkRateTaylorConstant S p b w*(d:ℝ)):=H2
      calc
        _=|(A-C)+(-(E-C))|:=by congr 1;ring
        _≤|A-C|+|E-C|:=by rw [←abs_neg (E-C)];exact abs_add_le _ _
        _≤_:=by
          have h:=add_le_add h1 h2
          apply h.trans_eq
          ring
    _=_:=by simp [nsmul_eq_mul,d,mul_assoc]
#print axioms actualRelativeBulkStep_integrable
#print axioms actualRelativeBulkRateIntegral_integrable
#print axioms actualRelativeBulkRateIntegral_meshSum
#print axioms actualRelativeBulkMesh_history_error
end
end ASEP1D
