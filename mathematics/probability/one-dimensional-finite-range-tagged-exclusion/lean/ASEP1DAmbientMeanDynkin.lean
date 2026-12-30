import ASEP1DAmbientInitialPalm
import ASEP1DActualAmbientCylinderDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def ambientMean (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ∫a,F (actualAmbientOrderEnvAdapted S t a) ∂pathLaw S ρ hρ hρ1 p hp
def palmMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ):ℝ:=∫η,F η ∂palmMeasure ρ hρ hρ1
theorem ambientMean_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (ambientMean S ρ hρ hρ1 p hp F):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>F (actualAmbientOrderEnvAdapted S t a)
  have hg:Measurable (Function.uncurry g):=hF.comp (actualAmbientOrderEnvAdapted_jointMeasurable S)
  exact (StronglyMeasurable.integral_prod_left (μ:=pathLaw S ρ hρ hρ1 p hp) hg.stronglyMeasurable).measurable
theorem ambientMean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |ambientMean S ρ hρ hρ1 p hp F t|≤C:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  unfold ambientMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=pathLaw S ρ hρ hρ1 p hp) (f:=fun a=>F (actualAmbientOrderEnvAdapted S t a)) (C:=C) (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
theorem palmMean_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C):
    |palmMean ρ hρ hρ1 F|≤C:=by
  unfold palmMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=palmMeasure ρ hρ hρ1) (f:=F) (C:=C) (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC a)
theorem ambientMean_initial (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    ambientMean S ρ hρ hρ1 p hp F 0=palmMean ρ hρ hρ1 F:=by
  unfold ambientMean palmMean
  rw [←integral_map ((actualAmbientOrderEnvAdapted_measurable S 0).mono (asepFiniteRangeMarkedNaturalPastLE _ 0) le_rfl).aemeasurable hF.aestronglyMeasurable,
    actualAmbientOrderEnvAdapted_initialLaw S hS ρ hρ hρ1 p hp]
theorem ambientMean_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t):
    ambientMean S ρ hρ hρ1 p hp F t-ambientMean S ρ hρ hρ1 p hp F s=
      ∫v in (s:ℝ)..(t:ℝ),ambientMean S ρ hρ hρ1 p hp (orderEnvGenerator S p R L F) v.toNNReal:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=orderEnvGenerator S p R L F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=actualAmbientCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at H
  have he:(fun a=>actualAmbientCylinder S F a t-actualAmbientCylinder S F a s)=ᵐ[μ](fun a=>F (actualAmbientOrderEnvAdapted S t a)-F (actualAmbientOrderEnvAdapted S s a)):=by
    filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha t,ha s];rfl
  have he2:(fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnv S a v.toNNReal))=ᵐ[μ]
      (fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualAmbientOrderEnvAdapted S v.toNNReal a)):=by
    filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    exact intervalIntegral.integral_congr fun v hv=>by rw [ha v.toNNReal]
  rw [integral_congr_ae he,integral_congr_ae he2] at H
  have hI(v:NNReal):Integrable (fun a=>F (actualAmbientOrderEnvAdapted S v a)) μ:=by
    apply Integrable.of_bound (hM.comp ((actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl)).stronglyMeasurable.aestronglyMeasurable C
    exact Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _
  rw [integral_sub (hI t) (hI s)] at H
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let g:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G (actualAmbientOrderEnvAdapted S v.toNNReal a)
  have hg:Measurable (Function.uncurry g):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hg0:Measurable (fun q:PathTime S=>G (actualAmbientOrderEnvAdapted S q.2 q.1)):=(orderEnvGenerator_measurable S p R L F hM).comp (actualAmbientOrderEnvAdapted_jointMeasurable S)
    change Measurable ((fun q:PathTime S=>G (actualAmbientOrderEnvAdapted S q.2 q.1)) ∘ (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)))
    exact hg0.comp Hm
  have hJ:Integrable (Function.uncurry g) (μ.prod ν):=by
    apply Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable ((∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C))
    exact Eventually.of_forall fun q=>by rw [Real.norm_eq_abs];exact orderEnvGenerator_bound S p hp R L hR hL F C hC _
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] at H ⊢
  change _ = ∫v,∫a,g a v ∂μ ∂ν
  rw [←integral_integral_swap hJ]
  exact H
#print axioms ambientMean_measurable
#print axioms ambientMean_bound
#print axioms palmMean_bound
#print axioms ambientMean_initial
#print axioms ambientMean_Dynkin
end
end ASEP1D
