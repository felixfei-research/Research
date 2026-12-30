import ASEP1DLabBackwardCurrentDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labMixture_conditionalFuture_weight (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (K:ℝ) (hK:0≤K) (hB:∀η,|F η|≤K):
    ∃ P:(ℤ→Bool)→ℝ,Measurable P∧(∀η,|P η|≤K)∧
      ∀g:LabTrajectory→ℝ,@Measurable _ _ (labPast s) _ g→∀C:ℝ,(∀a,|g a|≤C)→
      labMixtureWeightedMean S ρ hρ hρ1 p hp g F t=labMixtureWeightedMean S ρ hρ hρ1 p hp g P s:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let σ:=labCurrentSigma S s
  letI:MeasurableSpace LabTrajectory:=MeasurableSpace.pi
  let f:=fun a:LabTrajectory=>F (a t)
  let d:=@boundedConditional _ MeasurableSpace.pi σ μ f K
  let P:=d ∘ labConstantTrajectory
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hm:Measurable f:=hF.comp (measurable_pi_apply t)
  have hσ:σ≤(MeasurableSpace.pi:MeasurableSpace LabTrajectory):=(labCurrentSigma_lePast S s).trans (labPast_le s)
  have hd:@Measurable _ _ σ _ d:=boundedConditional_measurable _ _ _ _
  have db:∀a,|d a|≤K:=boundedConditional_bound _ _ _ _ hK
  obtain ⟨hP,hPd⟩:=labCurrent_factor S s d hd
  change Measurable P at hP
  change ∀a:LabTrajectory,d a=P (a s) at hPd
  have hPb:∀η,|P η|≤K:=fun η=>db (labConstantTrajectory η)
  refine ⟨P,hP,hPb,?_⟩
  intro g hg C hC
  have hgM:Measurable g:=hg.mono (labPast_le s) le_rfl
  have hfi:Integrable f μ:=Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using hB (a t))
  have hdi:Integrable d μ:=Integrable.of_bound (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using db a)
  let E:=fun a=>f a-d a
  have hEi:Integrable E μ:=hfi.sub hdi
  have h0(A:Set LabTrajectory)(hA:@MeasurableSet _ (labPast s) A):(∫a in A,E a ∂μ)=0:=by
    have H:=labMixture_conditionalFuture_sets S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s t hst A hA F hF K hK hB
    change (∫a in A,d a ∂μ)=∫a in A,f a ∂μ at H
    unfold E
    rw [integral_sub hfi.integrableOn hdi.integrableOn,←H,sub_self]
  have hgb:∀ᵐa∂μ,‖g a‖≤C:=Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using hC a
  have hGE:Integrable (fun a=>g a*E a) μ:=hEi.bdd_mul' hgM.stronglyMeasurable.aestronglyMeasurable hgb
  have hGF:Integrable (fun a=>g a*f a) μ:=hfi.bdd_mul' hgM.stronglyMeasurable.aestronglyMeasurable hgb
  have hGD:Integrable (fun a=>g a*d a) μ:=hdi.bdd_mul' hgM.stronglyMeasurable.aestronglyMeasurable hgb
  have H:=actualPalmIntegrablePastMultiplierZero (labPast_le s) μ E hEi h0 g hg.stronglyMeasurable hGE
  change (∫a,g a*(f a-d a) ∂μ)=0 at H
  simp_rw [mul_sub] at H
  rw [integral_sub hGF hGD] at H
  change (∫a,g a*f a ∂μ)=∫a,g a*P (a s) ∂μ
  simp_rw [←hPd]
  exact sub_eq_zero.mp H
#print axioms labMixture_conditionalFuture_weight
end
end ASEP1D
