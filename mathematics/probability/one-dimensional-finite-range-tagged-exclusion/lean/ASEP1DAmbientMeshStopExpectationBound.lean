import ASEP1DAmbientMeshStopObservables
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem centralGap_stoppedExpectation_bound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (a K:ℕ) (T:NNReal) (c:ℝ) (hc:0≤c)
    (hD:∀η,labTwoSided η→η∈centralGapGoodSet a K→ orderEnvGenerator S p R L F η≤ -c)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B)
    (ε:ℝ) (hε:0<ε):
    ∀ᶠn:ℕ in atTop,
      (∫ω in B,F (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp)+
        c*(∫ω in B,(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ) ∂pathLaw S ρ hρ hρ1 p hp)≤
        (∫ω in B,F (actualAmbientOrderEnvAdapted S 0 ω) ∂pathLaw S ρ hρ hρ1 p hp)+ε:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let J:=orderEnvGenerator S p R L F
  let G:=centralGapGoodSet a K
  let τ:=ambientMeshStopTime S G T
  let M:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hM0:0≤M:=(abs_nonneg (J default)).trans (orderEnvGenerator_bound S p hp R L hR hL F C hC _)
  have hG:∀η,|J η|≤M:=orderEnvGenerator_bound S p hp R L hR hL F C hC
  let X:=fun n ω=>(∫v in 0..(τ n ω:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal ω))+c*(τ n ω:ℝ)
  have hE:=centralGap_meshStopGenerator_errorIntegral S hS ρ hρ hρ1 p hp a K T J (orderEnvGenerator_measurable S p R L F hM) M c hM0 hc hG hD B
  have hErr:∀ᶠn:ℕ in atTop,(∫ω in B,max 0 (X n ω) ∂μ)<ε:=hE.eventually (gt_mem_nhds hε)
  filter_upwards [hErr] with n hn
  have hFI:=ambientMeshStop_evalIntegrable S ρ hρ hρ1 p hp G (centralGapGoodSet_measurable a K) T n F hM C hC
  have hF0:Integrable (fun ω=>F (actualAmbientOrderEnvAdapted S 0 ω)) μ:=Integrable.of_bound (hM.comp ((actualAmbientOrderEnvAdapted_measurable S 0).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact hC _)
  have hτI:=ambientMeshStop_timeIntegrable S ρ hρ hρ1 p hp G (centralGapGoodSet_measurable a K) T n
  have hJI:=ambientMeshStop_integralIntegrable S ρ hρ hρ1 p hp G (centralGapGoodSet_measurable a K) T n J (orderEnvGenerator_measurable S p R L F hM) M hG
  have hX:Integrable (X n) μ:=hJI.add (hτI.const_mul c)
  have hP:Integrable (fun ω=>max 0 (X n ω)) μ:=by
    apply Integrable.mono' hX.norm ((continuous_const.max continuous_id).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    exact Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _),max_le_iff,Real.norm_eq_abs];exact ⟨abs_nonneg _,le_abs_self _⟩
  have hXupper:(∫ω in B,X n ω ∂μ)≤ε:=(integral_mono (μ:=μ.restrict B) hX.integrableOn hP.integrableOn (fun ω=>le_max_right _ _)).trans hn.le
  change (∫ω in B,(∫v in 0..(ambientMeshStopTime S G T n ω:ℝ),J (actualAmbientOrderEnvAdapted S v.toNNReal ω))+c*(ambientMeshStopTime S G T n ω:ℝ) ∂pathLaw S ρ hρ hρ1 p hp)≤ε at hXupper
  rw [integral_add hJI.integrableOn (hτI.const_mul c).integrableOn,integral_const_mul] at hXupper
  have H:=ambientMeshStop_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC G (centralGapGoodSet_measurable a K) T n B hB
  change (∫ω in B,F (actualAmbientOrderEnvAdapted S (τ n ω) ω)-F (actualAmbientOrderEnvAdapted S 0 ω) ∂μ)=_ at H
  rw [integral_sub hFI.integrableOn hF0.integrableOn] at H
  change (∫ω in B,F (actualAmbientOrderEnvAdapted S (τ n ω) ω) ∂μ)+c*(∫ω in B,(τ n ω:ℝ) ∂μ)≤_
  linarith
#print axioms centralGap_stoppedExpectation_bound
end
end ASEP1D
