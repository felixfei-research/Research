import ASEP1DLineCylinderHistoryIntegralError
import ASEP1DRankStepMeshSecondMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 700000
def lineCylinderInterval (m:Bool) (S:Finset ℤ) (F:LineCylinderSpace) (s t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∫v in (s:ℝ)..(t:ℝ),F.1 (lineObserved m S a v.toNNReal)
theorem lineCylinderInterval_bound (m:Bool) (S:Finset ℤ) (F:LineCylinderSpace) (C:ℝ) (hC:∀η,|F.1 η|≤C)
    (s t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    |lineCylinderInterval m S F s t a|≤C*|(t:ℝ)-(s:ℝ)|:=by
  unfold lineCylinderInterval
  rw [←Real.norm_eq_abs (∫v in (s:ℝ)..(t:ℝ),F.1 (lineObserved m S a v.toNNReal))]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs];exact hC _)
theorem lineCylinderInterval_measurable (m:Bool) (S:Finset ℤ) (F:LineCylinderSpace) (s t:NNReal) (hst:s≤t):
    Measurable (lineCylinderInterval m S F s t):=by
  have hF:Measurable (F.1:(ℤ→Bool)→ℝ):=F.2.1
  have hM:Measurable (Function.uncurry (fun a v=>F.1 (lineObserved m S a v))):=by
    change Measurable (F.1 ∘ Function.uncurry (lineObserved m S))
    exact hF.comp (lineObserved_jointMeasurable m S)
  exact jointlyMeasurable_intervalIntegral (fun a v=>F.1 (lineObserved m S a v)) hM s t hst
theorem lineCylinderInterval_integrable (m:Bool) (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:LineCylinderSpace) (s t:NNReal) (hst:s≤t):Integrable (lineCylinderInterval m S F s t) (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨C,hC⟩:=F.2.2.1
  exact Integrable.of_bound (lineCylinderInterval_measurable m S F s t hst).stronglyMeasurable.aestronglyMeasurable _
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact lineCylinderInterval_bound m S F C hC s t a)
theorem lineCylinderInterval_add (m:Bool) (S:Finset ℤ) (F:LineCylinderSpace) (s t u:NNReal)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineCylinderInterval m S F s t a+lineCylinderInterval m S F t u a=lineCylinderInterval m S F s u a:=by
  have hF:Measurable (F.1:(ℤ→Bool)→ℝ):=F.2.1
  have hM:Measurable (fun v:ℝ=>F.1 (lineObserved m S a v.toNNReal)):=by
    have hN:Measurable Real.toNNReal:=by fun_prop
    have hP:Measurable (fun v:ℝ=>(a,v.toNNReal)):=measurable_const.prodMk hN
    have hO:Measurable (fun v:ℝ=>lineObserved m S a v.toNNReal):=by
      change Measurable (Function.uncurry (lineObserved m S) ∘ (fun v:ℝ=>(a,v.toNNReal)))
      exact (lineObserved_jointMeasurable m S).comp hP
    change Measurable (F.1 ∘ (fun v:ℝ=>lineObserved m S a v.toNNReal))
    exact hF.comp hO
  obtain ⟨C,hC⟩:=F.2.2.1
  have hI:∀v w:NNReal,IntervalIntegrable (fun x:ℝ=>F.1 (lineObserved m S a x.toNNReal)) volume (v:ℝ) (w:ℝ):=by
    intro v w
    rw [intervalIntegrable_iff]
    haveI:IsFiniteMeasure (volume.restrict (uIoc (v:ℝ) (w:ℝ))):=by
      rcases le_total (v:ℝ) (w:ℝ) with h|h
      · rw [uIoc_of_le h];infer_instance
      · rw [uIoc_of_ge h];infer_instance
    exact Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hC _)
  exact intervalIntegral.integral_add_adjacent_intervals (hI s t) (hI t u)
theorem lineCylinderInterval_meshSum (m:Bool) (S:Finset ℤ) (F:LineCylinderSpace) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (s d:NNReal) (n:ℕ):
    ∑i∈Finset.range n,lineCylinderInterval m S F (rankMeshTime s d i) (rankMeshTime s d (i+1)) a=
      lineCylinderInterval m S F s (rankMeshTime s d n) a:=by
  induction n with
  | zero=>simp [rankMeshTime,lineCylinderInterval]
  | succ n ih=>rw [Finset.sum_range_succ,ih,lineCylinderInterval_add m S F]
#print axioms lineCylinderInterval_bound
#print axioms lineCylinderInterval_measurable
#print axioms lineCylinderInterval_integrable
#print axioms lineCylinderInterval_add
#print axioms lineCylinderInterval_meshSum
end
end ASEP1D
