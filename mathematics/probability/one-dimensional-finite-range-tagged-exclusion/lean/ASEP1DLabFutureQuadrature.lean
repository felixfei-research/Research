import ASEP1DLabMovingBlockAverageBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labQuadIndex (s:NNReal) (n:ℕ) (v:ℝ):ℕ:=⌈(v-(s:ℝ))*(n+1:ℕ)⌉₊
def labQuadSample (s t:NNReal) (n i:ℕ):NNReal:=min t (s+(i:NNReal)/(n+1))
theorem labQuadSample_bounds (s t:NNReal) (hst:s≤t) (n i:ℕ):
    s≤labQuadSample s t n i ∧ labQuadSample s t n i≤t:=by
  unfold labQuadSample
  exact ⟨le_min hst (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩
theorem labQuadIndex_measurable (s:NNReal) (n:ℕ):Measurable (labQuadIndex s n):=by
  unfold labQuadIndex
  exact (Nat.ceil_mono (R:=ℝ)).measurable.comp ((measurable_id.sub measurable_const).mul measurable_const)
def labQuadValue (s t:NNReal) (n:ℕ) (F:(ℤ→Bool)→ℝ) (a:LabTrajectory) (v:ℝ):ℝ:=
  F (a (labQuadSample s t n (labQuadIndex s n v)))
theorem labQuadValue_future (s t:NNReal) (hst:s≤t) (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    @Measurable _ _ ((labFuture s).prod inferInstance) _ (fun q:LabTrajectory×ℝ=>labQuadValue s t n F q.1 q.2):=by
  letI:MeasurableSpace LabTrajectory:=labFuture s
  let H:=fun (i:ℕ) (a:LabTrajectory)=>F (a (labQuadSample s t n i))
  have hH:∀i,Measurable (H i):=fun i=>hF.comp (labFuture_eval s _ (labQuadSample_bounds s t hst n i).1)
  have hM:Measurable (fun q:ℕ×LabTrajectory=>H q.1 q.2):=measurable_countable_uncurry H hH
  exact hM.comp (((labQuadIndex_measurable s n).comp measurable_snd).prodMk measurable_fst)
theorem labQuadValue_past (s t:NNReal) (hst:s≤t) (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    @Measurable _ _ ((labPast t).prod inferInstance) _ (fun q:LabTrajectory×ℝ=>labQuadValue s t n F q.1 q.2):=by
  letI:MeasurableSpace LabTrajectory:=labPast t
  let H:=fun (i:ℕ) (a:LabTrajectory)=>F (a (labQuadSample s t n i))
  have hH:∀i,Measurable (H i):=fun i=>hF.comp (labPast_eval t _ (labQuadSample_bounds s t hst n i).2)
  have hM:Measurable (fun q:ℕ×LabTrajectory=>H q.1 q.2):=measurable_countable_uncurry H hH
  exact hM.comp (((labQuadIndex_measurable s n).comp measurable_snd).prodMk measurable_fst)
def labQuadIntegral (s t:NNReal) (n:ℕ) (F:(ℤ→Bool)→ℝ) (a:LabTrajectory):ℝ:=
  ∫v in (s:ℝ)..(t:ℝ),labQuadValue s t n F a v
theorem labQuadIntegral_future (s t:NNReal) (hst:s≤t) (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    @Measurable _ _ (labFuture s) _ (labQuadIntegral s t n F):=by
  letI:MeasurableSpace LabTrajectory:=labFuture s
  unfold labQuadIntegral
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))) (labQuadValue_future s t hst n F hF).stronglyMeasurable).measurable
theorem labQuadIntegral_past (s t:NNReal) (hst:s≤t) (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    @Measurable _ _ (labPast t) _ (labQuadIntegral s t n F):=by
  letI:MeasurableSpace LabTrajectory:=labPast t
  unfold labQuadIntegral
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))) (labQuadValue_past s t hst n F hF).stronglyMeasurable).measurable
#print axioms labQuadSample_bounds
#print axioms labQuadIndex_measurable
#print axioms labQuadValue_future
#print axioms labQuadValue_past
#print axioms labQuadIntegral_future
#print axioms labQuadIntegral_past
end
end ASEP1D
