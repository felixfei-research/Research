import ASEP1DAmbientMeshStopErrorLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem ambientMeshStopIntegral_measurable (S:Finset ℤ) (G:Set (ℤ→Bool)) (hG:MeasurableSet G) (T:NNReal) (n:ℕ)
    (J:(ℤ→Bool)→ℝ) (hJ:Measurable J) (M:ℝ) (hM:∀η,|J η|≤M):
    Measurable (fun a=>∫v in 0..(ambientMeshStopTime S G T n a:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal a)):=by
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  let good:=fun i a=>actualAmbientOrderEnvAdapted S (τ i) a∈G
  let f:=fun i (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>∫v in (τ i:ℝ)..(τ (i+1):ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal a)
  have hF(i:ℕ):Measurable (f i):=jointlyMeasurable_intervalIntegral (fun a v=>J (actualAmbientOrderEnvAdapted S v a)) (hJ.comp (actualAmbientOrderEnvAdapted_jointMeasurable S)) _ _ (hτ (Nat.le_succ i))
  have hGood:∀i,MeasurableSet {a|good i a}:=fun i=>((actualAmbientOrderEnvAdapted_measurable S _).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl) hG
  have he:∀a,∑i∈Finset.range (gridStop good (n+1) a),f i a=
      ∫v in 0..(ambientMeshStopTime S G T n a:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal a):=by
    intro a
    have hg:Measurable (fun v:ℝ=>J (actualAmbientOrderEnvAdapted S v.toNNReal a)):=hJ.comp (ambientState_realTimeMeasurable S a)
    have hI:∀i,IntervalIntegrable (fun v:ℝ=>J (actualAmbientOrderEnvAdapted S v.toNNReal a)) volume (τ i:ℝ) (τ (i+1):ℝ):=by
      intro i
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ i)))]
      apply Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable M
      exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hM _
    have H:=gridStopPrefix_integral (fun v:ℝ=>J (actualAmbientOrderEnvAdapted S v.toNNReal a)) (fun i=>(τ i:ℝ)) (fun i j hij=>NNReal.coe_le_coe.mpr (hτ hij)) hI (gridStop good (n+1) a)
    change _=∫v in (τ 0:ℝ)..(ambientMeshStopTime S G T n a:ℝ),_ at H
    rw [h0,NNReal.coe_zero] at H
    exact H
  have H:∀a,(∫v in 0..(ambientMeshStopTime S G T n a:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal a))=
      ∑i∈Finset.range (n+1),({a|gridAlive good i a}:Set _).indicator (f i) a:=by
    intro a;rw [←he,←gridStopPrefixSum good f];rfl
  simp_rw [H]
  apply Finset.measurable_sum
  intro i hi
  exact (hF i).indicator (gridAlive_measurable good i (fun j hj=>hGood j))
theorem centralGap_meshStopGenerator_errorIntegral (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (a K:ℕ) (T:NNReal) (G:(ℤ→Bool)→ℝ) (hG:Measurable G) (M c:ℝ) (hM:0≤M) (hc:0≤c)
    (hB:∀η,|G η|≤M) (hD:∀η,labTwoSided η→η∈centralGapGoodSet a K→G η≤ -c)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun n=>∫ω in B,max 0 ((∫v in 0..(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal ω))+
        c*(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ)) ∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let H:=centralGapGoodSet a K
  let τ:=ambientMeshStopTime S H T
  let X:=fun n ω=>(∫v in 0..(τ n ω:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal ω))+c*(τ n ω:ℝ)
  have hX(n:ℕ):Measurable (X n):=(ambientMeshStopIntegral_measurable S H (centralGapGoodSet_measurable a K) T n G hG M hB).add (measurable_const.mul ((show Measurable (fun x:NNReal=>(x:ℝ)) by fun_prop).comp (ambientMeshStopTime_measurable S H (centralGapGoodSet_measurable a K) T n)))
  have hE:=centralGap_meshStopGenerator_errorAE S hS ρ hρ hρ1 p hp a K T G hG M c hM hc hB hD
  have hR:Tendsto (fun n=>(M+c)*(rankMeshWidth 0 T n:ℝ)) atTop (𝓝 0):=by
    have H:Tendsto (fun n=>(rankMeshWidth 0 T n:ℝ)) atTop (𝓝 0):=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [rankMeshWidth_small 0 T (zero_le _) ε hε] with n hn
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
      exact hn
    simpa only [mul_zero] using (tendsto_const_nhds (x:=M+c)).mul H
  apply boundedPositiveError_integralZero (μ.restrict B) X (fun n=>(hX n).stronglyMeasurable.aestronglyMeasurable) ((M+c)*(T:ℝ)) (by positivity) _ _ hR (ae_restrict_of_ae hE)
  intro n
  filter_upwards [] with ω
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>G (actualAmbientOrderEnvAdapted S v.toNNReal ω)) (a:=0) (b:=(τ n ω:ℝ)) (C:=M) (fun v hv=>by rw [Real.norm_eq_abs];exact hB _)
  have hτ0:0≤(τ n ω:ℝ):=by positivity
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hτ0] at h
  have ht:((τ n ω:NNReal):ℝ)≤T:=NNReal.coe_le_coe.mpr (ambientMeshStopTime_le S H T n ω)
  unfold X
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity:c*(τ n ω:ℝ)≥0)]
  nlinarith only [h,mul_le_mul_of_nonneg_left ht (add_nonneg hM hc)]
#print axioms ambientMeshStopIntegral_measurable
#print axioms centralGap_meshStopGenerator_errorIntegral
end
end ASEP1D
