import ASEP1DLineWeightedIncrement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem lineDynkinIncrement_crossZero (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal):
    ∫ω,lineDynkinIncrement m S hS p hp L hL hZ F 0 s ω*lineDynkinIncrement m S hS p hp L hL hZ F s d ω∂pathLaw S ρ hρ hρ1 p hp=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let X:=lineDynkinIncrement m S hS p hp L hL hZ F s d
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  obtain ⟨C,hC⟩:=F.2.2.1
  obtain ⟨D,hD⟩:=G.2.2.1
  have hC0:0≤C:=(abs_nonneg _).trans (hC (fun _=>false))
  have hD0:0≤D:=(abs_nonneg _).trans (hD (fun _=>false))
  let K:=2*C+D*(d:ℝ)
  have hK:0≤K:=by unfold K;positivity
  have hX:=lineDynkinIncrement_measurable m S hS p hp L hL hZ F s d
  have hXB:∀ω,|X ω|≤K:=lineDynkinIncrement_bound m S hS p hp L hL hZ F s d C D hC hD
  have hPast(H:LineCylinderSpace) (t:NNReal) (ht:t≤s):@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) (fun ω=>H.1 (lineObserved m S ω t)):=by
    have E:=@Measurable.comp _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ _ _ _ H.2.1 (lineObserved_adapted m S t)
    exact E.stronglyMeasurable.mono (asepFiniteRangeMarkedNaturalPastMono _ ht)
  have hZero(H:LineCylinderSpace)(t:NNReal)(ht:t≤s)(B:ℝ)(hB:∀η,|H.1 η|≤B):
      ∫ω,H.1 (lineObserved m S ω t)*X ω∂μ=0:=by
    have E:=hPast H t ht
    exact lineDynkinIncrement_weightedZero m S hS ρ hρ hρ1 p hp hpos L hL hZ F s d _ E
      (Integrable.of_bound (E.mono (asepFiniteRangeMarkedNaturalPastLE _ _)).aestronglyMeasurable B (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact hB _))
  let ν:=volume.restrict (Ioc (0:ℝ) (s:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let q:=fun (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:ℝ)=>G.1 (lineObserved m S ω t.toNNReal)*X ω
  have hq:Measurable (Function.uncurry q):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hg0:Measurable (fun q:PathTime S=>G.1 (lineObserved m S q.1 q.2)):=G.2.1.comp (lineObserved_jointMeasurable m S)
    exact (hg0.comp Hm).mul (hX.comp measurable_fst)
  have hQ:Integrable (Function.uncurry q) (μ.prod ν):=by
    apply Integrable.of_bound hq.stronglyMeasurable.aestronglyMeasurable (D*K)
    apply Eventually.of_forall;intro x
    change ‖G.1 (lineObserved m S x.1 x.2.toNNReal)*X x.1‖≤_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hD _) (hXB _) (abs_nonneg _) hD0
  have hI: (∫ω,(∫t in 0..(s:ℝ),G.1 (lineObserved m S ω t.toNNReal))*X ω∂μ)=0:=by
    have e:∀ω,(∫t in 0..(s:ℝ),G.1 (lineObserved m S ω t.toNNReal))*X ω=∫t in 0..(s:ℝ),q ω t:=by intro ω;exact (intervalIntegral.integral_mul_const (X ω) (fun t=>G.1 (lineObserved m S ω t.toNNReal))).symm
    simp_rw [e,intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
    change (∫ω,∫t,q ω t∂ν∂μ)=0
    rw [integral_integral_swap hQ]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) (s:ℝ)) measurableSet_Ioc] with t ht
    have ht':t.toNNReal≤s:=by exact Real.toNNReal_le_iff_le_coe.mpr ht.2
    exact hZero G t.toNNReal ht' D hD
  let f:=fun t ω=>F.1 (lineObserved m S ω t)
  let A:=fun ω=>∫t in 0..(s:ℝ),G.1 (lineObserved m S ω t.toNNReal)
  have hF(t:NNReal):Measurable (f t):=F.2.1.comp ((lineObserved_adapted m S t).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  have hAm:Measurable A:=jointlyMeasurable_intervalIntegral (fun ω t=>G.1 (lineObserved m S ω t)) (G.2.1.comp (lineObserved_jointMeasurable m S)) 0 s (zero_le _)
  have hFI(t:NNReal):Integrable (fun ω=>f t ω*X ω) μ:=Integrable.of_bound ((hF t).mul hX).stronglyMeasurable.aestronglyMeasurable (C*K) (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hC _) (hXB _) (abs_nonneg _) hC0)
  have hAI:Integrable (fun ω=>A ω*X ω) μ:=by
    apply Integrable.of_bound (hAm.mul hX).stronglyMeasurable.aestronglyMeasurable ((D*(s:ℝ))*K)
    apply Eventually.of_forall;intro ω
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul _ (hXB _) (abs_nonneg _) (by positivity)
    unfold A
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(s:ℝ)) (C:=D) (f:=fun t=>G.1 (lineObserved m S ω t.toNNReal)) (fun t ht=>by rw [Real.norm_eq_abs];exact hD _)
    simpa [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg s)] using H
  change (∫ω,lineDynkinIncrement m S hS p hp L hL hZ F 0 s ω*X ω∂μ)=0
  unfold lineDynkinIncrement
  simp only [zero_add,NNReal.coe_zero]
  change (∫ω,(f s ω-f 0 ω-A ω)*X ω∂μ)=0
  simp_rw [sub_mul]
  change (∫ω,((fun ω=>f s ω*X ω)-(fun ω=>f 0 ω*X ω)) ω-A ω*X ω∂μ)=0
  rw [integral_sub ((hFI s).sub (hFI 0)) hAI]
  simp only [Pi.sub_apply]
  rw [integral_sub (hFI s) (hFI 0)]
  change (∫ω,F.1 (lineObserved m S ω s)*X ω∂μ)-(∫ω,F.1 (lineObserved m S ω 0)*X ω∂μ)-(∫ω,A ω*X ω∂μ)=0
  rw [hZero F s le_rfl C hC,hZero F 0 (zero_le _) C hC,hI]
  ring
#print axioms lineDynkinIncrement_crossZero
end
end ASEP1D
