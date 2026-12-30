import ASEP1DLabFutureResidualExtension
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labMixtureBackward_naturalFutureDynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (A:Set LabTrajectory) (hA:@MeasurableSet _ (labFuture t) A):
    labMixtureWeightedMean S ρ hρ hρ1 p hp (A.indicator (fun _=>1)) F s-
      labMixtureWeightedMean S ρ hρ hρ1 p hp (A.indicator (fun _=>1)) F t=
    ∫u in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp (A.indicator (fun _=>1)) (labEnvGenerator S (reversedLineRate p) R L F) u.toNNReal :=by
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  let D:=labEnvGenerator S q R L F
  have hD:Measurable D:=labEnvGenerator_measurable S q R L F hM
  let K:ℝ:=(∑z∈S,q z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hDb:∀η,|D η|≤K:=labEnvGenerator_bound S q hq R L hR (by linarith:0≤L) F C hC
  have hr:0<1-ρ:=by linarith
  have hr1:1-ρ<1:=by linarith
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=pathLaw S (1-ρ) hr hr1 q hq
  let X:=particleLabBackwardResidual S F D s t
  let Y:=particleLabBackwardResidual S (F∘labComplement) (D∘labComplement) s t
  have hi:Integrable X μ:=particleLabBackwardResidual_integrable S ρ hρ hρ1 p hp F D hM hD C K hC hDb s t hst
  have hj:Integrable Y ν:=particleLabBackwardResidual_integrable S _ hr hr1 q hq _ _ (hM.comp labComplement_measurable) (hD.comp labComplement_measurable) C K (fun a=>hC _) (fun a=>hDb _) s t hst
  let U:=fun B:Set LabTrajectory=>ρ*(∫a in labTrajectory S ⁻¹' B,X a ∂μ)+(1-ρ)*(∫a in holeLabTrajectory S ⁻¹' B,Y a ∂ν)
  let V:=fun B:Set LabTrajectory=>labMixtureWeightedMean S ρ hρ hρ1 p hp (B.indicator (fun _=>1)) F s-
      labMixtureWeightedMean S ρ hρ hρ1 p hp (B.indicator (fun _=>1)) F t-
      ∫u in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp (B.indicator (fun _=>1)) D u.toNNReal
  have hUV(B:Set LabTrajectory)(hB:MeasurableSet B):V B=U B:=by
    have h1:=labMixtureBackwardResidual_weight S ρ hρ hρ1 p hp F D hM hD C K hC hDb s t hst (B.indicator (fun _=>1)) (measurable_const.indicator hB) 1 (by norm_num) (fun a=>by by_cases ha:a∈B<;>simp [ha])
    change V B=ρ*(∫a,(B.indicator (fun _=>(1:ℝ)) ∘ labTrajectory S) a*X a ∂μ)+(1-ρ)*(∫a,(B.indicator (fun _=>(1:ℝ)) ∘ holeLabTrajectory S) a*Y a ∂ν) at h1
    have he1:(fun a=>(B.indicator (fun _=>(1:ℝ)) ∘ labTrajectory S) a*X a)=(labTrajectory S ⁻¹' B).indicator X:=by ext a;by_cases h:labTrajectory S a∈B<;>simp [h,Function.comp_def]
    have he2:(fun a=>(B.indicator (fun _=>(1:ℝ)) ∘ holeLabTrajectory S) a*Y a)=(holeLabTrajectory S ⁻¹' B).indicator Y:=by ext a;by_cases h:holeLabTrajectory S a∈B<;>simp [h,Function.comp_def]
    rw [he1,he2,integral_indicator (hB.preimage (labTrajectory_measurable S)),integral_indicator (hB.preimage (holeLabTrajectory_measurable S))] at h1
    exact h1
  have h0(B:Set LabTrajectory)(hB:B∈labFutureEvents t):U B=0:=by
    have hBm:MeasurableSet B:=labFuture_le t B (MeasurableSpace.measurableSet_generateFrom hB)
    rw [←hUV B hBm]
    exact sub_eq_zero.mpr (labMixtureBackward_futureEventDynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst B hB)
  have H:=labFutureResidual_extend μ ν (labTrajectory S) (holeLabTrajectory S) (labTrajectory_measurable S) (holeLabTrajectory_measurable S) X Y hi hj ρ (1-ρ) t h0 A hA
  change U A=0 at H
  rw [←hUV A (labFuture_le t A hA)] at H
  exact sub_eq_zero.mp H
#print axioms labMixtureBackward_naturalFutureDynkin
end
end ASEP1D
