import ASEP1DTagWeightedPartitionExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 16000000
theorem actualTagArrowRateAt_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (z:{z:Site//z∈embeddedSupport S}):
    Measurable (fun q:PathTime S=>actualTagArrowRateAt S p z q.1 q.2):=
  (asepFiniteRangeMarkedRateMeasurable (embeddedSupport S) (embeddedRate p) z).comp (asepFiniteRangeMarkedJointRegularizationJointMeasurable (embeddedSupport S))
theorem actualTagArrowRate_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (z:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    |actualTagArrowRateAt S p z a t|≤embeddedRate p z.val:=by
  unfold actualTagArrowRateAt
  rw [abs_of_nonneg (asepFiniteRangeMarkedRateBounds _ _ (embeddedRate_nonneg p hp) z _).1]
  exact (asepFiniteRangeMarkedRateBounds _ _ (embeddedRate_nonneg p hp) z _).2
theorem actualTagArrowRateTime_intervalIntegrable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (z:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    IntervalIntegrable (fun v:ℝ=>actualTagArrowRateAt S p z a v.toNNReal) volume (s:ℝ) (t:ℝ):=by
  have hm:Measurable (fun x:ℝ=>actualTagArrowRateAt S p z a x.toNNReal):=(actualTagArrowRateAt_jointMeasurable S p z).comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))
  rw [intervalIntegrable_iff]
  haveI:IsFiniteMeasure (volume.restrict (uIoc (s:ℝ) (t:ℝ))):=by
    rcases le_total (s:ℝ) (t:ℝ) with h|h
    · rw [uIoc_of_le h];infer_instance
    · rw [uIoc_of_ge h];infer_instance
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (embeddedRate p z.val)
    (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using actualTagArrowRate_bound S p hp z a x.toNNReal)
theorem actualTagArrowWeighted_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (z:{z:Site//z∈embeddedSupport S}) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→NNReal→ℝ)
    (hg:∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))
    (hgM:Measurable (Function.uncurry g))
    (C:ℝ) (hC:0≤C) (hgC:∀a v,|g a v|≤C)
    (hGreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃b,leftConstantAt (g a) t b)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t)):
    (∫a in B,actualTagArrowWeightedCount S z a s t (g a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*actualTagArrowRateAt S p z a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  let f:=fun n a=>actualTagArrowWeightedPartition S z a s t (g a) n
  let q:=fun n a=>weightedRatePartition s t n (g a) (actualTagArrowRateAt S p z a)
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
  have hQ:∀n,Integrable (q n) μ:=by
    intro n
    let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    unfold q weightedRatePartition
    change Integrable (fun a=>∑i∈Finset.range (n+1),g a (τ i)*actualTagArrowRateIntegral S p z a (τ i) (τ (i+1))) μ
    apply integrable_finset_sum;intro i hi
    exact (actualTagArrowRateIntegral_integrable S ρ hρ hρ1 p hp z _ _ (hτ (Nat.le_succ i))).bdd_mul'
      ((hg (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE D (τ i))).aestronglyMeasurable
      (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a (τ i))
  have hFbound:∀n,∀ᵐa∂μ,‖f n a‖≤C*actualTagArrowCount S z a s t:=by
    intro n
    exact Eventually.of_forall fun a=>actualTagArrowWeightedPartition_bound S z a s t hst (g a) C (hgC a) n
  have hQbound:∀n,∀ᵐa∂μ,‖q n a‖≤C*(embeddedRate p z.val)*((t:ℝ)-(s:ℝ)):=by
    intro n
    apply Eventually.of_forall;intro a
    exact weightedRatePartition_bound s t hst n (g a) (actualTagArrowRateAt S p z a) C (embeddedRate p z.val) hC (embeddedRate_nonneg p hp z.val) (hgC a) (fun v=>actualTagArrowRate_bound S p hp z a _)
  have hFlim:∀ᵐa∂μ,Tendsto (fun n=>f n a) atTop (𝓝 (actualTagArrowWeightedCount S z a s t (g a))):=by
    filter_upwards [tagArrowCount_locallyRegAE S ρ hρ hρ1 p hp z,hGreg] with a hf hg
    have H:=actualTagArrowWeightedPartition_eventuallyExact S z a s t hst (g a) hf.1 hf.2 hg.1 hg.2
    exact tendsto_const_nhds.congr' (H.mono fun n hn=>hn.symm)
  have hQlim:∀ᵐa∂μ,Tendsto (fun n=>q n a) atTop (𝓝 (∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*actualTagArrowRateAt S p z a v.toNNReal)):=by
    filter_upwards [hGreg] with a ha
    have hI:=actualTagArrowRateTime_intervalIntegrable S p hp z a
    have hIg:∀v u:NNReal,IntervalIntegrable (fun v:ℝ=>g a v.toNNReal*actualTagArrowRateAt S p z a v.toNNReal) volume (v:ℝ) (u:ℝ):=by
      intro v u
      have hm:Measurable (fun x:ℝ=>g a x.toNNReal):=hgM.comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))
      have hr:Measurable (fun x:ℝ=>actualTagArrowRateAt S p z a x.toNNReal):=(actualTagArrowRateAt_jointMeasurable S p z).comp (measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop))
      rw [intervalIntegrable_iff]
      haveI:IsFiniteMeasure (volume.restrict (uIoc (v:ℝ) (u:ℝ))):=by
        rcases le_total (v:ℝ) (u:ℝ) with h|h
        · rw [uIoc_of_le h];infer_instance
        · rw [uIoc_of_ge h];infer_instance
      exact Integrable.of_bound (hm.mul hr).stronglyMeasurable.aestronglyMeasurable (C*(embeddedRate p z.val))
        (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgC a _) (actualTagArrowRate_bound S p hp z a _) (abs_nonneg _) hC)
    exact weightedRatePartition_tendsto s t hst (g a) (actualTagArrowRateAt S p z a) C (embeddedRate p z.val) hC (embeddedRate_nonneg p hp z.val)
      (hgC a) (fun v=>actualTagArrowRate_bound S p hp z a _) hI hIg ha.1 ha.2
  have HF:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun a=>C*actualTagArrowCount S z a s t)
    (fun n=>(hF n).integrableOn.aestronglyMeasurable)
    ((actualTagArrowCount_integrable S ρ hρ hρ1 p hp z s t).const_mul C).integrableOn
    (fun n=>ae_restrict_of_ae (hFbound n)) (ae_restrict_of_ae hFlim)
  have HQ:=tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun _=>C*(embeddedRate p z.val)*((t:ℝ)-(s:ℝ)))
    (fun n=>(hQ n).integrableOn.aestronglyMeasurable) (integrable_const _)
    (fun n=>ae_restrict_of_ae (hQbound n)) (ae_restrict_of_ae hQlim)
  have HE:∀n,(∫a in B,f n a ∂μ)=∫a in B,q n a ∂μ:=fun n=>actualTagArrowWeightedPartition_expectation S hS ρ hρ hρ1 p hp z s t hst B hB g hg C hgC n
  exact tendsto_nhds_unique HF (HQ.congr (fun n=>(HE n).symm))
#print axioms actualTagArrowRateAt_jointMeasurable
#print axioms actualTagArrowRate_bound
#print axioms actualTagArrowRateTime_intervalIntegrable
#print axioms actualTagArrowWeighted_compensation
end
end ASEP1D
