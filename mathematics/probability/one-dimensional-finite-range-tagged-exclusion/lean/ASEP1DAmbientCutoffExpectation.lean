import ASEP1DDoubleIntegralSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem ambientWeightedCountCutoff_integrable_expectation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (φ:ℝ→ℝ) (hφ:Measurable φ) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B) (K:ℕ):
    Integrable (fun a=>ambientWeightedCountCutoff S F φ a s t K) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a in B,ambientWeightedCountCutoff S F φ a s t K ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),ambientRateCutoff S p F φ a v.toNNReal K) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let I:Finset ℤ:=Finset.Icc (-(K:ℤ)) (K:ℤ)
  let g:=fun (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) a v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v)*relativeArrowRateAt S p b i a v
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hres:=fun b i=>ambientTransformedWeighted_integrable_compensation S hS ρ hρ hρ1 p hp hpos b i R L hR hL (hZ _ (embeddedDirection_mem S i)) F hF hM C hC φ hφ hφB s t hst B hB
  have hG:∀b i,Measurable (Function.uncurry (g b i)):=fun b i=>
    (hφ.comp (ambientArrowCoefficientAdapted_jointMeasurable S b i.val.1 F hM)).mul (relativeArrowRateAt_jointMeasurable S p b i)
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hGB:∀b i a v,|g b i a v|≤2*C*p i.val.1:=by
    intro b i a v
    unfold g
    rw [abs_mul]
    exact mul_le_mul (hφB _ (ambientArrowCoefficientAdapted_bound S b i.val.1 F C hC a v)) (relativeArrowRateAt_bound S p hp b i a v) (abs_nonneg _) (by positivity)
  have hI:∀b i,Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),g b i a v.toNNReal) μ:=by
    intro b i
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (g b i) (hG b i) s t hst).stronglyMeasurable.aestronglyMeasurable (2*C*p i.val.1*|(t:ℝ)-(s:ℝ)|)
    apply Eventually.of_forall;intro a
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by simpa [Real.norm_eq_abs] using hGB b i a v.toNNReal)
  have hInt:∀b i a,IntervalIntegrable (fun v:ℝ=>g b i a v.toNNReal) volume (s:ℝ) (t:ℝ):=by
    intro b i a
    have Hm:Measurable (fun v:NNReal=>(a,v)):=measurable_const.prodMk measurable_id
    have Hg:Measurable (g b i a):=by
      change Measurable ((Function.uncurry (g b i)) ∘ (fun v:NNReal=>(a,v)))
      exact (hG b i).comp Hm
    exact boundedTime_intervalIntegrable (g b i a) Hg (2*C*p i.val.1) (hGB b i a) s t
  have H:∀a,(∫v in (s:ℝ)..(t:ℝ),ambientRateCutoff S p F φ a v.toNNReal K)=∑i:{z:Site//z∈embeddedSupport S},∑b∈I,∫v in (s:ℝ)..(t:ℝ),g b i a v.toNNReal:=by
    intro a
    change (∫v in (s:ℝ)..(t:ℝ),∑i:{z:Site//z∈embeddedSupport S},∑b∈I,g b i a v.toNNReal)=_
    exact intervalIntegral_double_sum Finset.univ I (fun i b v=>g b i a v.toNNReal) (s:ℝ) (t:ℝ) (fun i hi b hb=>hInt b i a)
  let f:=fun (i:{z:Site//z∈embeddedSupport S}) b a=>relativeArrowWeightedCount S b i a s t (fun v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v))
  let q:=fun (i:{z:Site//z∈embeddedSupport S}) b a=>∫v in (s:ℝ)..(t:ℝ),g b i a v.toNNReal
  have Hsum:=integral_double_sum_match μ B Finset.univ I f q (fun i hi b hb=>(hres b i).1) (fun i hi b hb=>hI b i) (fun i hi b hb=>(hres b i).2)
  refine ⟨Hsum.1,?_⟩
  simp_rw [H]
  exact Hsum.2
#print axioms ambientWeightedCountCutoff_integrable_expectation
end
end ASEP1D
