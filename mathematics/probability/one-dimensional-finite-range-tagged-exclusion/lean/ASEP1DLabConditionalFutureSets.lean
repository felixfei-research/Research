import ASEP1DGenericBoundedConditional
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labMixture_conditionalFuture_sets (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (A:Set LabTrajectory) (hA:@MeasurableSet _ (labPast s) A)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (K:ℝ) (hK:0≤K) (hB:∀η,|F η|≤K):
    let μ:=labMixtureLaw S ρ hρ hρ1 p hp
    let d:=@boundedConditional _ MeasurableSpace.pi (labCurrentSigma S s) μ (fun a=>F (a t)) K
    ∫a in A,d a ∂μ=∫a in A,F (a t) ∂μ:=by
  dsimp only
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let σ:=labCurrentSigma S s
  letI:MeasurableSpace LabTrajectory:=MeasurableSpace.pi
  let c:=@clippedConditional _ MeasurableSpace.pi σ μ A
  let f:=A.indicator (fun _=>(1:ℝ))
  let g:=fun a:LabTrajectory=>F (a t)
  let d:=@boundedConditional _ MeasurableSpace.pi σ μ g K
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hσ:σ≤(MeasurableSpace.pi:MeasurableSpace LabTrajectory):=(labCurrentSigma_lePast S s).trans (labPast_le s)
  have hA0:MeasurableSet A:=labPast_le s A hA
  have hc:@Measurable _ _ σ _ c:=clippedConditional_measurable _ _ _
  have hd:@Measurable _ _ σ _ d:=boundedConditional_measurable _ _ _ _
  have cb:∀a,0≤c a∧c a≤1:=clippedConditional_bounds _ _ _
  have db:∀a,|d a|≤K:=boundedConditional_bound _ _ _ _ hK
  have ci:Integrable c μ:=Integrable.of_bound (hc.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (cb a).1];exact (cb a).2)
  have di:Integrable d μ:=Integrable.of_bound (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using db a)
  have fi:Integrable f μ:=(integrable_const 1).indicator hA0
  have hgm:Measurable g:=hF.comp (measurable_pi_apply t)
  have gi:Integrable g μ:=Integrable.of_bound hgm.stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using hB (a t))
  have cBound:∃ C:ℝ,∀a:LabTrajectory,‖c a‖≤C:=⟨1,fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (cb a).1];exact (cb a).2⟩
  have dBound:∃ C:ℝ,∀a:LabTrajectory,‖d a‖≤C:=⟨K,fun a=>by simpa only [Real.norm_eq_abs] using db a⟩
  have fd:Integrable (fun a=>f a*d a) μ:=by simpa only [mul_comm] using fi.bdd_mul (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable dBound
  have cd:Integrable (fun a=>c a*d a) μ:=by simpa only [mul_comm] using ci.bdd_mul (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable dBound
  have gc:Integrable (fun a=>g a*c a) μ:=by simpa only [mul_comm] using gi.bdd_mul (hc.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable cBound
  have dc:Integrable (fun a=>d a*c a) μ:=by simpa only [mul_comm] using di.bdd_mul (hc.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable cBound
  have H1:=clippedConditional_orthogonal σ hσ μ A hA0 d hd.stronglyMeasurable K db
  change (∫a,(f a-c a)*d a ∂μ)=0 at H1
  simp_rw [sub_mul] at H1
  rw [integral_sub fd cd] at H1
  have H2:=boundedConditional_orthogonal σ hσ μ g gi K (fun a=>hB (a t)) c hc.stronglyMeasurable 1 (fun a=>by rw [abs_of_nonneg (cb a).1];exact (cb a).2)
  change (∫a,(g a-d a)*c a ∂μ)=0 at H2
  simp_rw [sub_mul] at H2
  rw [integral_sub gc dc] at H2
  have H3:=congrArg (fun k:Measure (ℤ→Bool)=>∫η,F η ∂k)
    (labMixtureMarkov_measure S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s t hst A hA)
  change (∫η,F η ∂Measure.map (fun a:LabTrajectory=>a t) (μ.restrict A))=
      ∫η,F η ∂Measure.map (fun a:LabTrajectory=>a t) (μ.withDensity (fun a=>ENNReal.ofReal (c a))) at H3
  have hm:Measurable (fun a:LabTrajectory=>a t):=measurable_pi_apply t
  rw [integral_map hm.aemeasurable hF.stronglyMeasurable.aestronglyMeasurable,integral_map hm.aemeasurable hF.stronglyMeasurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ((hc.mono hσ le_rfl).ennreal_ofReal) (Eventually.of_forall fun a=>ENNReal.ofReal_lt_top)] at H3
  change (∫a in A,g a ∂μ)=∫a,(ENNReal.ofReal (c a)).toReal • g a ∂μ at H3
  simp_rw [ENNReal.toReal_ofReal (cb _).1,smul_eq_mul] at H3
  change (∫a in A,d a ∂μ)=∫a in A,g a ∂μ
  calc
    _ = ∫a,f a*d a ∂μ := by rw [show f=(A.indicator (fun _=>(1:ℝ))) by rfl,labIndicator_mul_eq,integral_indicator hA0]
    _ = ∫a,c a*d a ∂μ := sub_eq_zero.mp H1
    _ = ∫a,d a*c a ∂μ := by simp only [mul_comm]
    _ = ∫a,g a*c a ∂μ := (sub_eq_zero.mp H2).symm
    _ = ∫a,c a*g a ∂μ := by simp only [mul_comm]
    _ = _ := H3.symm
#print axioms labMixture_conditionalFuture_sets
end
end ASEP1D
