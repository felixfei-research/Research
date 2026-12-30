import ASEP1DRelativeArrowRatePhysical
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem integrable_of_ae_limit_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (f:ℕ→Ω→ℝ) (g B:Ω→ℝ)
    (hf:∀n,Integrable (f n) μ) (hB:Integrable B μ)
    (hbound:∀n,∀ᵐa∂μ,‖f n a‖≤B a)
    (hlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (g a))):
    Integrable g μ:=by
  have hg:=aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hf n).aestronglyMeasurable) hlim
  apply hB.mono' hg
  filter_upwards [hlim,ae_all_iff.mpr hbound] with a ha hb
  exact le_of_tendsto ha.norm (Eventually.of_forall hb)
theorem actualRelativeBulkWeightedCount_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s≤t)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→NNReal→ℝ)
    (hg:∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))
    (C:ℝ) (hC:0≤C) (hgC:∀a v,|g a v|≤C)
    (hGreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃b,leftConstantAt (g a) t b)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t)):
    Integrable (fun a=>actualRelativeBulkWeightedCount S b w a s t (g a)) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  let f:=fun n a=>actualRelativeBulkWeightedPartition S b w a s t (g a) n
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
  have hFbound:∀n,∀ᵐa∂μ,‖f n a‖≤C*actualRelativeBulkCount S b w a s t:=by
    intro n
    filter_upwards [actualRelativeBulkCount_addAE S ρ hρ hρ1 p hp b w] with a ha
    exact actualRelativeBulkWeightedPartition_bound S b w a s t hst (g a) C (hgC a) ha n
  have hFlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (actualRelativeBulkWeightedCount S b w a s t (g a))):=by
    filter_upwards [actualRelativeBulkRecord_locallyRegAE S ρ hρ hρ1 p hp b w,actualRelativeBulkJumpTimes_finiteAE S ρ hρ hρ1 p hp b w,hGreg] with a hf hfin hg
    have H:=actualRelativeBulkWeightedPartition_eventuallyExact S b w a s t hst (g a) hf.1 hf.2 hg.1 hg.2 hfin
    exact tendsto_const_nhds.congr' (H.mono fun n hn=>hn.symm)
  exact integrable_of_ae_limit_bound μ f _ _ hF ((actualRelativeBulkCount_integrable S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst).const_mul C) hFbound hFlim
theorem actualTagArrowWeightedCount_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (z:{z:Site//z∈embeddedSupport S}) (s t:NNReal) (hst:s≤t)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→NNReal→ℝ)
    (hg:∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))
    (C:ℝ) (hC:0≤C) (hgC:∀a v,|g a v|≤C)
    (hGreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃b,leftConstantAt (g a) t b)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t)):
    Integrable (fun a=>actualTagArrowWeightedCount S z a s t (g a)) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  let f:=fun n a=>actualTagArrowWeightedPartition S z a s t (g a) n
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hF:∀n,Integrable (f n) μ:=by
    intro n
    let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    unfold f actualTagArrowWeightedPartition
    apply integrable_finset_sum;intro i hi
    exact (actualTagArrowCount_integrable S ρ hρ hρ1 p hp z _ _).bdd_mul'
      ((hg (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE D (τ i))).aestronglyMeasurable
      (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a (τ i))
  have hFbound:∀n,∀ᵐa∂μ,‖f n a‖≤C*actualTagArrowCount S z a s t:=by
    intro n
    exact Eventually.of_forall fun a=>actualTagArrowWeightedPartition_bound S z a s t hst (g a) C (hgC a) n
  have hFlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (actualTagArrowWeightedCount S z a s t (g a))):=by
    filter_upwards [tagArrowCount_locallyRegAE S ρ hρ hρ1 p hp z,hGreg] with a hf hg
    have H:=actualTagArrowWeightedPartition_eventuallyExact S z a s t hst (g a) hf.1 hf.2 hg.1 hg.2
    exact tendsto_const_nhds.congr' (H.mono fun n hn=>hn.symm)
  exact integrable_of_ae_limit_bound μ f _ _ hF ((actualTagArrowCount_integrable S ρ hρ hρ1 p hp z s t).const_mul C) hFbound hFlim
#print axioms integrable_of_ae_limit_bound
#print axioms actualRelativeBulkWeightedCount_integrable
#print axioms actualTagArrowWeightedCount_integrable
end
end ASEP1D
