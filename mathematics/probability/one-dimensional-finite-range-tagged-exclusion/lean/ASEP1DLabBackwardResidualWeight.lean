import ASEP1DLabResidualAdd
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labBackwardResidual_weightZero (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (g:LabTrajectory→ℝ) (hg:@Measurable _ _ (labFuture t) _ g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*labBackwardResidual S p R L F s t a∂labMixtureLaw S ρ hρ hρ1 p hp)=0:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let E:=labBackwardResidual S p R L F s t
  let B:=2*C+((∑z∈S,reversedLineRate p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C))*((t:ℝ)-(s:ℝ))
  have hE:Measurable E:=(labBackwardResidual_future S p R L F hM s t hst).mono (labFuture_le s) le_rfl
  have hEb:∀a,|E a|≤B:=labBackwardResidual_bound S p hp s t hst R L hR (by omega) F C hC
  have hEi:Integrable E μ:=Integrable.of_bound hE.stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hEb _)
  have Hg:Measurable g:=hg.mono (labFuture_le t) le_rfl
  have hGE:Integrable (fun a=>g a*E a) μ:=Integrable.of_bound (Hg.mul hE).stronglyMeasurable.aestronglyMeasurable (K*B) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgK _) (hEb _) (abs_nonneg _) hK)
  have h0(A:Set LabTrajectory)(hA:@MeasurableSet _ (labFuture t) A):(∫a in A,E a∂μ)=0:=by
    have H:=labBackwardResidual_eventZero S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst A hA
    have he:(fun a=>A.indicator (fun _=>(1:ℝ)) a*E a)=A.indicator E:=by ext a;by_cases ha:a∈A<;>simp [ha]
    change (∫a,A.indicator (fun _=>(1:ℝ)) a*E a∂μ)=0 at H
    rw [he,integral_indicator (labFuture_le t A hA)] at H
    exact H
  exact actualPalmIntegrablePastMultiplierZero (labFuture_le t) μ E hEi h0 g hg.stronglyMeasurable hGE
#print axioms labBackwardResidual_weightZero
end
end ASEP1D
