import ASEP1DLabCurrentConditionalFactor
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labPastFuture_sandwich (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (A:Set LabTrajectory) (hA:@MeasurableSet _ (labPast s) A)
    (B:Set (ℤ→Bool)) (hB:MeasurableSet B):
    let μ:=labMixtureLaw S ρ hρ hρ1 p hp
    let σ:=labCurrentSigma S s
    let c:=@clippedConditional _ MeasurableSpace.pi σ μ A
    let d:=@clippedConditional _ MeasurableSpace.pi σ μ ((fun a:LabTrajectory=>a t) ⁻¹' B)
    ∫a in A, d a ∂μ = ∫a in A, B.indicator (fun _=>(1:ℝ)) (a t) ∂μ := by
  dsimp only
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let σ:=labCurrentSigma S s
  letI : MeasurableSpace LabTrajectory := MeasurableSpace.pi
  let C:=(fun a:LabTrajectory=>a t) ⁻¹' B
  let c:=@clippedConditional _ MeasurableSpace.pi σ μ A
  let d:=@clippedConditional _ MeasurableSpace.pi σ μ C
  let f:=A.indicator (fun _=>(1:ℝ))
  let g:=C.indicator (fun _=>(1:ℝ))
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hσ:σ≤(MeasurableSpace.pi:MeasurableSpace LabTrajectory):=(labCurrentSigma_lePast S s).trans (labPast_le s)
  have hA0:@MeasurableSet LabTrajectory MeasurableSpace.pi A:=labPast_le s A hA
  have hC:@MeasurableSet LabTrajectory MeasurableSpace.pi C:=hB.preimage (measurable_pi_apply t)
  have hc:@Measurable _ _ σ _ c:=clippedConditional_measurable _ _ _
  have hd:@Measurable _ _ σ _ d:=clippedConditional_measurable _ _ _
  have cb:∀a,0≤c a∧c a≤1:=clippedConditional_bounds _ _ _
  have db:∀a,0≤d a∧d a≤1:=clippedConditional_bounds _ _ _
  have ci:Integrable c μ:=Integrable.of_bound (hc.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (cb a).1];exact (cb a).2)
  have di:Integrable d μ:=Integrable.of_bound (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (db a).1];exact (db a).2)
  have fi:Integrable f μ:=(integrable_const 1).indicator hA0
  have gi:Integrable g μ:=(integrable_const 1).indicator hC
  have hbnd(k:LabTrajectory→ℝ)(hk:∀a,0≤k a∧k a≤1):∃ K:ℝ,∀a,‖k a‖≤K:=⟨1, fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hk a).1];exact (hk a).2⟩
  have fd:Integrable (fun a=>f a*d a) μ:=by simpa only [mul_comm] using fi.bdd_mul (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable (hbnd d db)
  have cd:Integrable (fun a=>c a*d a) μ:=by simpa only [mul_comm] using ci.bdd_mul (hd.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable (hbnd d db)
  have gc:Integrable (fun a=>g a*c a) μ:=by simpa only [mul_comm] using gi.bdd_mul (hc.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable (hbnd c cb)
  have dc:Integrable (fun a=>d a*c a) μ:=by simpa only [mul_comm] using di.bdd_mul (hc.mono hσ le_rfl).stronglyMeasurable.aestronglyMeasurable (hbnd c cb)
  have H1:=clippedConditional_orthogonal σ hσ μ A hA0 d hd.stronglyMeasurable 1 (fun a=>by rw [abs_of_nonneg (db a).1];exact (db a).2)
  change (∫a,(f a-c a)*d a ∂μ)=0 at H1
  simp_rw [sub_mul] at H1
  rw [integral_sub fd cd] at H1
  have H2:=clippedConditional_orthogonal σ hσ μ C hC c hc.stronglyMeasurable 1 (fun a=>by rw [abs_of_nonneg (cb a).1];exact (cb a).2)
  change (∫a,(g a-d a)*c a ∂μ)=0 at H2
  simp_rw [sub_mul] at H2
  rw [integral_sub gc dc] at H2
  have H3:=congrArg (fun k:Measure (ℤ→Bool)=>k B)
    (labMixtureMarkov_measure S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s t hst A hA)
  change Measure.map (fun a:LabTrajectory=>a t) (μ.restrict A) B=
    Measure.map (fun a:LabTrajectory=>a t) (μ.withDensity (fun a=>ENNReal.ofReal (c a))) B at H3
  rw [Measure.map_apply (measurable_pi_apply t) hB,Measure.restrict_apply hC,Measure.map_apply (measurable_pi_apply t) hB,withDensity_apply _ hC] at H3
  change μ (C∩A) = ∫⁻a in C, ENNReal.ofReal (c a) ∂μ at H3
  rw [←ofReal_integral_eq_lintegral_ofReal ci.integrableOn (Eventually.of_forall fun a=>(cb a).1)] at H3
  have H4:=congrArg ENNReal.toReal H3
  rw [ENNReal.toReal_ofReal (integral_nonneg fun a=>(cb a).1)] at H4
  have fdeq:(fun a=>f a*d a)=A.indicator d:=by ext a;unfold f;by_cases H:a∈A<;>simp [H]
  have gceq:(fun a=>g a*c a)=C.indicator c:=by ext a;unfold g;by_cases H:a∈C<;>simp [H]
  have geq:(fun a:LabTrajectory=>B.indicator (fun _=>(1:ℝ)) (a t))=C.indicator (fun _=>(1:ℝ)):=by rfl
  change (∫a in A,d a ∂μ)=∫a in A,B.indicator (fun _=>(1:ℝ)) (a t) ∂μ
  calc
    (∫a in A,d a ∂μ) = ∫a,f a*d a ∂μ := by rw [fdeq,integral_indicator hA0]
    _ = ∫a,c a*d a ∂μ := sub_eq_zero.mp H1
    _ = ∫a,d a*c a ∂μ := by apply integral_congr_ae; exact Eventually.of_forall fun a=>mul_comm _ _
    _ = ∫a,g a*c a ∂μ := (sub_eq_zero.mp H2).symm
    _ = (μ (C∩A)).toReal := by rw [gceq,integral_indicator hC,←H4]
    _ = ∫a in A,B.indicator (fun _=>(1:ℝ)) (a t) ∂μ := by
      rw [geq,integral_indicator hC,integral_const]
      simp [Measure.real,Measure.restrict_restrict hC,Set.inter_comm]
#print axioms labPastFuture_sandwich
end
end ASEP1D
