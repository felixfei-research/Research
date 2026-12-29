import ASEPFiniteRangeCloudEnvObservable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeCloudEnvObsAbsoluteMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (t:NNReal):
    (∫a,|asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t| ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤‖f‖:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let X:=fun a=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a t
  have hX:MemLp X 2 μ:=asepFiniteRangeCloudEnvObsMemLp D hD ρ hρ hρ1 p hp hpos f t
  have hI:Integrable (fun a=>|X a|) μ:=(hX.integrable (by norm_num)).norm
  have hSq:Integrable (fun a=>X a^2) μ:=(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hS:(∫a,X a^2 ∂μ)≤‖f‖^2:=by
    unfold X
    rw [asepFiniteRangeCloudEnvObsSquareMean D hD ρ hρ hρ1 p hp hpos]
    exact pow_le_pow_left₀ (norm_nonneg _) (actualPalmCloudBernoulliRealLpNormLE ρ hρ hρ1 f) 2
  apply _root_.le_of_forall_pos_le_add
  intro e he
  let δ:=‖f‖+e
  have hδ:0<δ:=by unfold δ;positivity
  have hD:‖f‖^2≤δ^2:=pow_le_pow_left₀ (norm_nonneg _) (by unfold δ;linarith) 2
  have hA:(∫a,2*δ*|X a| ∂μ)≤∫a,X a^2+δ^2 ∂μ:=by
    apply integral_mono (hI.const_mul (2*δ)) (hSq.add (integrable_const _))
    intro a;change 2*δ*|X a|≤X a^2+δ^2;nlinarith [sq_nonneg (|X a|-δ),sq_abs (X a)]
  rw [integral_const_mul,integral_add hSq (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hA
  change (∫a,|X a| ∂μ)≤δ
  by_contra! hn
  nlinarith [mul_pos hδ (sub_pos.mpr hn),hS.trans hD]

theorem asepFiniteRangeCloudEnvObsTimeProductIntegrable (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (T:NNReal):
    Integrable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f z.1 z.2.toNNReal)
      ((asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp).prod (volume.restrict (Ioc 0 (T:ℝ)))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let X:=fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f z.1 z.2.toNNReal
  have hX:Measurable X:=asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 f
  apply (integrable_prod_iff' hX.stronglyMeasurable.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun v=>(asepFiniteRangeCloudEnvObsMemLp D hD ρ hρ hρ1 p hp hpos f v.toNNReal).integrable (by norm_num),?_⟩
  have hm:Measurable (fun v:ℝ=>∫a,‖X (a,v)‖ ∂μ):=by
    have hY:Measurable (fun z:ℝ×(ASEPFiniteRangeMarkedRealTimePath D)=>‖X (z.2,z.1)‖):=(hX.norm.comp measurable_swap)
    exact (StronglyMeasurable.integral_prod_right hY.stronglyMeasurable).measurable
  apply Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖f‖
  exact Eventually.of_forall fun v=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    simpa only [X,Real.norm_eq_abs] using asepFiniteRangeCloudEnvObsAbsoluteMean D hD ρ hρ hρ1 p hp hpos f v.toNNReal

def asepFiniteRangeCloudEnvAdditive (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (T:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in 0..(T:ℝ),asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal

theorem asepFiniteRangeCloudEnvAdditiveMeasurable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (T:NNReal):
    Measurable (asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f T):=by
  unfold asepFiniteRangeCloudEnvAdditive
  have he:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>∫v in 0..(T:ℝ),asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal)=
    (fun a=>∫v in Ioc 0 (T:ℝ),asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal):=by funext a;exact intervalIntegral.integral_of_le T.2
  rw [he]
  exact (StronglyMeasurable.integral_prod_right (asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 f).stronglyMeasurable).measurable

theorem asepFiniteRangeCloudEnvIntegralAllAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀T:NNReal,IntervalIntegrable
      (fun v=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal) volume 0 T:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H:∀ᵐa ∂μ,∀N:ℕ,IntegrableOn (fun v=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal) (Ioc 0 (N:ℝ)) volume:=by
    rw [ae_all_iff]
    intro N
    exact (asepFiniteRangeCloudEnvObsTimeProductIntegrable D hD ρ hρ hρ1 p hp hpos f (N:NNReal)).prod_right_ae
  filter_upwards [H] with a ha
  intro T
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(T:ℝ) from T.2)]
  obtain ⟨N,hN⟩:=exists_nat_ge (T:ℝ)
  exact (ha N).mono_set (Ioc_subset_Ioc_right hN)

theorem asepFiniteRangeCloudEnvAdditiveContinuousAE (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,Continuous (fun t:NNReal=>asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a):=by
  filter_upwards [asepFiniteRangeCloudEnvIntegralAllAE D hD ρ hρ hρ1 p hp hpos f] with a ha
  let X:=fun v:ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal
  have hI:∀l u:ℝ,IntervalIntegrable X volume l u:=by
    have hAll:∀t:ℝ,IntervalIntegrable X volume 0 t:=by
      intro t
      by_cases ht:0≤t
      · have H:=ha t.toNNReal
        simpa only [X,Real.coe_toNNReal _ ht] using H
      · have hneg:t≤0:=le_of_not_ge ht
        apply IntervalIntegrable.symm
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hneg]
        have he:X=ᶠ[ae (volume.restrict (Ioc t 0))] fun _=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a 0:=by
          filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
          unfold X
          rw [Real.toNNReal_eq_zero.mpr hv.2]
        exact (integrable_const _).congr he.symm
    intro l u
    exact (hAll l).symm.trans (hAll u)
  exact (intervalIntegral.continuous_primitive hI 0).comp NNReal.continuous_coe

#print axioms asepFiniteRangeCloudEnvObsAbsoluteMean
#print axioms asepFiniteRangeCloudEnvObsTimeProductIntegrable
#print axioms asepFiniteRangeCloudEnvAdditiveMeasurable
#print axioms asepFiniteRangeCloudEnvIntegralAllAE
#print axioms asepFiniteRangeCloudEnvAdditiveContinuousAE
end
end ASEPTwoPin
