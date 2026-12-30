import ASEP1DLabPairIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labConditional_weight (S:Finset ℤ) (s:NNReal) (μ:Measure LabTrajectory) [IsFiniteMeasure μ]
    (C:Set LabTrajectory) (hC:MeasurableSet C) (G:(ℤ→Bool)→ℝ) (hG:Measurable G)
    (K:ℝ) (hK:∀η,|G η|≤K):
    (∫a,(@clippedConditional _ MeasurableSpace.pi (labCurrentSigma S s) μ C) a * G (a s) ∂μ)=
      ∫a,C.indicator (fun _=>(1:ℝ)) a*G (a s) ∂μ:=by
  let σ:=labCurrentSigma S s
  letI : MeasurableSpace LabTrajectory:=MeasurableSpace.pi
  let d:=@clippedConditional _ MeasurableSpace.pi σ μ C
  let f:=C.indicator (fun _=>(1:ℝ))
  have hσ:σ≤(MeasurableSpace.pi:MeasurableSpace LabTrajectory):=(labCurrentSigma_lePast S s).trans (labPast_le s)
  have hd:@Measurable _ _ σ _ d:=clippedConditional_measurable _ _ _
  have hb:∀a,0≤d a∧d a≤1:=clippedConditional_bounds _ _ _
  have di:Integrable d μ:=Integrable.of_bound (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hb a).1];exact (hb a).2)
  have fi:Integrable f μ:=(integrable_const 1).indicator hC
  have Gm:@Measurable _ _ σ _ (fun a:LabTrajectory=>G (a s)):=hG.comp (labCurrentEval_measurable S s)
  have Gm0:Measurable (fun a:LabTrajectory=>G (a s)):=Gm.mono hσ le_rfl
  have Gbound:∃ C:ℝ,∀a:LabTrajectory,‖G (a s)‖≤C:=⟨K,fun a=>by simpa only [Real.norm_eq_abs] using hK (a s)⟩
  have fg:Integrable (fun a=>f a*G (a s)) μ:=by simpa only [mul_comm] using fi.bdd_mul Gm0.stronglyMeasurable.aestronglyMeasurable Gbound
  have dg:Integrable (fun a=>d a*G (a s)) μ:=by simpa only [mul_comm] using di.bdd_mul Gm0.stronglyMeasurable.aestronglyMeasurable Gbound
  have H:=clippedConditional_orthogonal σ hσ μ C hC (fun a:LabTrajectory=>G (a s)) Gm.stronglyMeasurable K (fun a=>hK _)
  change (∫a,(f a-d a)*G (a s) ∂μ)=0 at H
  simp_rw [sub_mul] at H
  rw [integral_sub fg dg] at H
  exact (sub_eq_zero.mp H).symm

#print axioms labConditional_weight
end
end ASEP1D
