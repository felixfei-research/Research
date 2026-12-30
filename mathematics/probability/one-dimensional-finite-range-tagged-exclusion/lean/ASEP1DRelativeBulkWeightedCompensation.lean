import ASEP1DRelativeBulkWeightedPartitionExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 16000000
theorem actualRelativeBulkWeighted_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→NNReal→ℝ)
    (hg:∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))
    (hgM:Measurable (Function.uncurry g))
    (C:ℝ) (hC:0≤C) (hgC:∀a v,|g a v|≤C)
    (hGreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃b,leftConstantAt (g a) t b)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t)):
    (∫a in B,actualRelativeBulkWeightedCount S b w a s t (g a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*actualRelativeBulkRateAt S p b w a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  let f:=fun n a=>actualRelativeBulkWeightedPartition S b w a s t (g a) n
  let q:=fun n a=>weightedRatePartition s t n (g a) (actualRelativeBulkRateAt S p b w a)
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hF:∀n,Integrable (f n) μ:=by
    intro n
    let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    unfold f actualRelativeBulkWeightedPartition
    apply integrable_finset_sum;intro i hi
    exact (actualRelativeBulkCount_integrable S hS ρ hρ hρ1 p hp hpos b w hb hw _ _ (hτ (Nat.le_succ i))).bdd_mul'
      ((hg (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE D (τ i))).aestronglyMeasurable
      (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a (τ i))
  have hQ:∀n,Integrable (q n) μ:=by
    intro n
    let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    unfold q weightedRatePartition
    change Integrable (fun a=>∑i∈Finset.range (n+1),g a (τ i)*actualRelativeBulkRateIntegral S p b w a (τ i) (τ (i+1))) μ
    apply integrable_finset_sum;intro i hi
    exact (actualRelativeBulkRateIntegral_integrable S ρ hρ hρ1 p hp b w _ _ (hτ (Nat.le_succ i))).bdd_mul'
      ((hg (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE D (τ i))).aestronglyMeasurable
      (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a (τ i))
  have hFbound:∀n,∀ᵐa∂μ,‖f n a‖≤C*actualRelativeBulkCount S b w a s t:=by
    intro n
    filter_upwards [actualRelativeBulkCount_addAE S ρ hρ hρ1 p hp b w] with a ha
    exact actualRelativeBulkWeightedPartition_bound S b w a s t hst (g a) C (hgC a) ha n
  have hQbound:∀n,∀ᵐa∂μ,‖q n a‖≤C*p w*((t:ℝ)-(s:ℝ)):=by
    intro n
    apply Eventually.of_forall;intro a
    exact weightedRatePartition_bound s t hst n (g a) (actualRelativeBulkRateAt S p b w a) C (p w) hC (hp w) (hgC a) (fun v=>relativeBulkRate_bound p hp b w _)
  have hFlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (actualRelativeBulkWeightedCount S b w a s t (g a))):=by
    filter_upwards [actualRelativeBulkRecord_locallyRegAE S ρ hρ hρ1 p hp b w,actualRelativeBulkJumpTimes_finiteAE S ρ hρ hρ1 p hp b w,hGreg] with a hf hfin hg
    have H:=actualRelativeBulkWeightedPartition_eventuallyExact S b w a s t hst (g a) hf.1 hf.2 hg.1 hg.2 hfin
    exact tendsto_const_nhds.congr' (H.mono fun n hn=>hn.symm)
  have hQlim:∀ᵐa∂μ,Tendsto (fun n=>q n a) atTop (𝓝 (∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*actualRelativeBulkRateAt S p b w a v.toNNReal)):=by
    filter_upwards [hGreg] with a ha
    have hI:=actualRelativeBulkRateTime_intervalIntegrable S p hp b w a
    have hIg:∀v u:NNReal,IntervalIntegrable (fun v:ℝ=>g a v.toNNReal*actualRelativeBulkRateAt S p b w a v.toNNReal) volume (v:ℝ) (u:ℝ):=by
      intro v u
      have hm:Measurable (fun x:ℝ=>g a x.toNNReal):=hgM.comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))
      have hr:Measurable (fun x:ℝ=>actualRelativeBulkRateAt S p b w a x.toNNReal):=(actualRelativeBulkRateAt_jointMeasurable S p b w).comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))
      rw [intervalIntegrable_iff]
      haveI:IsFiniteMeasure (volume.restrict (uIoc (v:ℝ) (u:ℝ))):=by
        rcases le_total (v:ℝ) (u:ℝ) with h|h
        · rw [uIoc_of_le h];infer_instance
        · rw [uIoc_of_ge h];infer_instance
      exact Integrable.of_bound (hm.mul hr).stronglyMeasurable.aestronglyMeasurable (C*p w)
        (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgC a _) (relativeBulkRate_bound p hp b w _) (abs_nonneg _) hC)
    exact weightedRatePartition_tendsto s t hst (g a) (actualRelativeBulkRateAt S p b w a) C (p w) hC (hp w)
      (hgC a) (fun v=>relativeBulkRate_bound p hp b w _) hI hIg ha.1 ha.2
  have HF:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>C*actualRelativeBulkCount S b w a s t)
    (fun n=>(hF n).integrableOn.aestronglyMeasurable)
    ((actualRelativeBulkCount_integrable S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst).const_mul C).integrableOn
    (fun n=>ae_restrict_of_ae (hFbound n)) (ae_restrict_of_ae hFlim)
  have HQ:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun _=>C*p w*((t:ℝ)-(s:ℝ)))
    (fun n=>(hQ n).integrableOn.aestronglyMeasurable) (integrable_const _)
    (fun n=>ae_restrict_of_ae (hQbound n)) (ae_restrict_of_ae hQlim)
  have HE:∀n,(∫a in B,f n a ∂μ)=∫a in B,q n a ∂μ:=fun n=>actualRelativeBulkWeightedPartition_expectation S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst B hB g hg C hgC n
  exact tendsto_nhds_unique HF (HQ.congr (fun n=>(HE n).symm))
#print axioms actualRelativeBulkWeighted_compensation
end
end ASEP1D
