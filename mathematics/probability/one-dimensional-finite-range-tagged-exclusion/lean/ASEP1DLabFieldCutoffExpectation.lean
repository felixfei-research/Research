import ASEP1DLabFieldCutoffPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labFieldRateCutoff (S:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (K:ℕ):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    labFieldWeight S q b i.val.1 a t*relativeArrowRateAt S p b i a t
theorem labFieldWeightedCountCutoff_integrable_expectation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B) (K:ℕ):
    Integrable (fun a=>labFieldWeightedCountCutoff S q a s t K) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a in B,labFieldWeightedCountCutoff S q a s t K ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p q a v.toNNReal K) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let I:Finset ℤ:=Finset.Icc (-(K:ℤ)) (K:ℤ)
  let g:=fun (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) a v=>labFieldWeight S q b i.val.1 a v*relativeArrowRateAt S p b i a v
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hres:=fun b i=>labFieldWeight_compensation S hS ρ hρ hρ1 p hp hpos q C hC hBq b i s t hst B hB
  have hG:∀b i,Measurable (Function.uncurry (g b i)):=fun b i=>
    (labFieldWeight_joint S q b i.val.1).mul (relativeArrowRateAt_jointMeasurable S p b i)
  have hGB:∀b i a v,|g b i a v|≤C*p i.val.1:=by
    intro b i a v
    unfold g
    rw [abs_mul]
    exact mul_le_mul (hBq _ _) (relativeArrowRateAt_bound S p hp b i a v) (abs_nonneg _) (by positivity)
  have hI:∀b i,Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),g b i a v.toNNReal) μ:=by
    intro b i
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (g b i) (hG b i) s t hst).stronglyMeasurable.aestronglyMeasurable (C*p i.val.1*|(t:ℝ)-(s:ℝ)|)
    apply Eventually.of_forall;intro a
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by simpa [Real.norm_eq_abs] using hGB b i a v.toNNReal)
  have hInt:∀b i a,IntervalIntegrable (fun v:ℝ=>g b i a v.toNNReal) volume (s:ℝ) (t:ℝ):=by
    intro b i a
    have Hm:Measurable (fun v:NNReal=>(a,v)):=measurable_const.prodMk measurable_id
    have Hg:Measurable (g b i a):=by
      change Measurable ((Function.uncurry (g b i)) ∘ (fun v:NNReal=>(a,v)))
      exact (hG b i).comp Hm
    exact boundedTime_intervalIntegrable (g b i a) Hg (C*p i.val.1) (hGB b i a) s t
  have H:∀a,(∫v in (s:ℝ)..(t:ℝ),labFieldRateCutoff S p q a v.toNNReal K)=∑i:{z:Site//z∈embeddedSupport S},∑b∈I,∫v in (s:ℝ)..(t:ℝ),g b i a v.toNNReal:=by
    intro a
    change (∫v in (s:ℝ)..(t:ℝ),∑i:{z:Site//z∈embeddedSupport S},∑b∈I,g b i a v.toNNReal)=_
    exact intervalIntegral_double_sum Finset.univ I (fun i b v=>g b i a v.toNNReal) (s:ℝ) (t:ℝ) (fun i hi b hb=>hInt b i a)
  let f:=fun (i:{z:Site//z∈embeddedSupport S}) b a=>relativeArrowWeightedCount S b i a s t (labFieldWeight S q b i.val.1 a)
  let q:=fun (i:{z:Site//z∈embeddedSupport S}) b a=>∫v in (s:ℝ)..(t:ℝ),g b i a v.toNNReal
  have Hsum:=integral_double_sum_match μ B Finset.univ I f q (fun i hi b hb=>(hres b i).1) (fun i hi b hb=>hI b i) (fun i hi b hb=>(hres b i).2)
  refine ⟨Hsum.1,?_⟩
  simp_rw [H]
  exact Hsum.2
#print axioms labFieldWeightedCountCutoff_integrable_expectation
end
end ASEP1D
