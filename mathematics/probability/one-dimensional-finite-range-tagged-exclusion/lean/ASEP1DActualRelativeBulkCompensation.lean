import ASEP1DRelativeBulkMeshHistoryError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem relativeBulkMeshSum_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (s t:NNReal) (n:ℕ):
    Integrable (relativeBulkMeshSum S b w s t n) (pathLaw S ρ hρ hρ1 p hp):=by
  unfold relativeBulkMeshSum
  exact integrable_finset_sum _ (fun i _=>actualRelativeBulkStep_integrable S ρ hρ hρ1 p hp b w _ _)
theorem actualRelativeBulk_history_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    (∫a in B,actualRelativeBulkCount S b w a s t ∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,actualRelativeBulkRateIntegral S p b w a s t ∂pathLaw S ρ hρ hρ1 p hp):=by
  rcases eq_or_lt_of_le hst with rfl|hst'
  · have he:∀a,actualRelativeBulkCount S b w a s s=0:=by
      intro a;unfold actualRelativeBulkCount;split_ifs with h
      · apply Finset.sum_eq_zero;intro v hv;exact if_neg (fun h=>not_lt_of_ge h.2 h.1)
      · rfl
    simp [actualRelativeBulkRateIntegral,he]
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let g:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>actualRelativeBulkCount S b w a s t
  let E:=∫a in B,actualRelativeBulkRateIntegral S p b w a s t ∂μ
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=actualRelativeBulkCount_meshL1 S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst'
  have hg:Integrable g μ:=H.1.integrable (by norm_num)
  have hlim:Tendsto (fun n=>(eLpNorm (relativeBulkMeshSum S b w s t n-g) 1 μ).toReal) atTop (𝓝 0):=by
    have H0:=(ENNReal.tendsto_toReal (a:=0) (by norm_num)).comp H.2
    change Tendsto (fun n=>(eLpNorm (relativeBulkMeshSum S b w s t n-g) 1 μ).toReal) atTop (𝓝 ((0:ENNReal).toReal)) at H0
    simpa only [ENNReal.toReal_zero] using H0
  have hK0:0≤relativeBulkTaylorConstant S p b w:=relativeBulkTaylorConstant_nonneg S p b w
  have hK1:0≤relativeBulkRateRateConstant S p b w:=relativeBulkRateRateConstant_nonneg S p hp b w
  have hK2:0≤relativeBulkRateTaylorConstant S p b w:=relativeBulkRateTaylorConstant_nonneg S p hp b w
  have hst0:0≤(t:ℝ)-(s:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  let K:=((t:ℝ)-(s:ℝ))*(relativeBulkTaylorConstant S p b w+relativeBulkRateRateConstant S p b w+relativeBulkRateTaylorConstant S p b w*((t:ℝ)-(s:ℝ)))
  have hK:0≤K:=mul_nonneg hst0 (add_nonneg (add_nonneg hK0 hK1) (mul_nonneg hK2 hst0))
  have Hmesh:∀ᶠn:ℕ in atTop,|(∫a in B,relativeBulkMeshSum S b w s t n a ∂μ)-E|≤K*(rankMeshWidth s t n:ℝ):=by
    filter_upwards [rankMeshValid_eventually S p hpos s t hst] with n hn
    have Hn:=actualRelativeBulkMesh_history_error S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst' B hB n hn
    apply Hn.trans
    have h1:((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ)=(t:ℝ)-(s:ℝ):=by
      have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
      simpa [NNReal.coe_sub hst] using H
    have h2:(rankMeshWidth s t n:ℝ)≤(t:ℝ)-(s:ℝ):=by rw [←NNReal.coe_sub hst];exact NNReal.coe_le_coe.mpr (rankMeshWidth_le s t n)
    calc
      _=(((n+1:ℕ):ℝ)*(rankMeshWidth s t n:ℝ))*
        (relativeBulkTaylorConstant S p b w+relativeBulkRateRateConstant S p b w+relativeBulkRateTaylorConstant S p b w*(rankMeshWidth s t n:ℝ))*(rankMeshWidth s t n:ℝ):=by ring
      _≤_:=by rw [h1];unfold K;gcongr
  change (∫a in B,g a ∂μ)=E
  apply sub_eq_zero.mp
  by_contra hne
  let ε:=|(∫a in B,g a ∂μ)-E|
  have hε:0<ε:=abs_pos.mpr hne
  have hl:∀ᶠn in atTop,(eLpNorm (relativeBulkMeshSum S b w s t n-g) 1 μ).toReal<ε/2:=(tendsto_order.mp hlim).2 _ (by linarith)
  have hwidth:=rankMeshWidth_small s t hst (ε/(2*(K+1))) (div_pos hε (by linarith))
  obtain ⟨n,⟨hn,hwn⟩,hm⟩:=((hl.and hwidth).and Hmesh).exists
  have hnorm:=integral_set_difference_le_L1 μ (relativeBulkMeshSum S b w s t n) g (relativeBulkMeshSum_integrable S ρ hρ hρ1 p hp b w s t n) hg B
  have hnorm':|(∫a in B,g a ∂μ)-∫a in B,relativeBulkMeshSum S b w s t n a ∂μ|≤(eLpNorm (relativeBulkMeshSum S b w s t n-g) 1 μ).toReal:=by rw [abs_sub_comm];exact hnorm
  have hk':K*(rankMeshWidth s t n:ℝ)<ε/2:=by
    have H: (rankMeshWidth s t n:ℝ)*(2*(K+1))<ε:=(lt_div_iff₀ (by linarith:0<2*(K+1))).mp hwn
    have hp0:0≤(rankMeshWidth s t n:ℝ):=(rankMeshWidth s t n).2
    nlinarith
  have H:ε≤|(∫a in B,g a ∂μ)-∫a in B,relativeBulkMeshSum S b w s t n a ∂μ|+
      |(∫a in B,relativeBulkMeshSum S b w s t n a ∂μ)-E|:=by
    unfold ε
    calc
      _=|((∫a in B,g a ∂μ)-∫a in B,relativeBulkMeshSum S b w s t n a ∂μ)+((∫a in B,relativeBulkMeshSum S b w s t n a ∂μ)-E)|:=by congr 1;ring
      _≤_:=abs_add_le _ _
  linarith
#print axioms relativeBulkMeshSum_integrable
#print axioms actualRelativeBulk_history_compensation
end
end ASEP1D
