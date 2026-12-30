import ASEP1DLabPairRect
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000

theorem labIndicator_mul_eq (U:Set LabTrajectory) (H:LabTrajectory→ℝ):
    (fun a=>U.indicator (fun _=>(1:ℝ)) a*H a)=U.indicator H:=by
  funext a;by_cases h:a∈U<;>simp [h]

theorem labMixture_reversePairAdd (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal)
    (hs:Measure.map (fun a:LabTrajectory=>(a 0,a s)) (labMixtureLaw S ρ hρ hρ1 p hp)=
       Measure.map (fun a:LabTrajectory=>(a s,a 0)) (labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))))
    (ht:Measure.map (fun a:LabTrajectory=>(a 0,a t)) (labMixtureLaw S ρ hρ hρ1 p hp)=
       Measure.map (fun a:LabTrajectory=>(a t,a 0)) (labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z)))):
    Measure.map (fun a:LabTrajectory=>(a 0,a (s+t))) (labMixtureLaw S ρ hρ hρ1 p hp)=
       Measure.map (fun a:LabTrajectory=>(a (s+t),a 0)) (labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))) :=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  let ν:=labMixtureLaw S ρ hρ hρ1 q hq
  have hpos':0<∑z∈S,q z:=by unfold q;rw [reversedLineRate_sum S hSym p];exact hpos
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  haveI:IsProbabilityMeasure ν:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  change Measure.map (fun a:LabTrajectory=>(a 0,a (s+t))) μ=Measure.map (fun a:LabTrajectory=>(a (s+t),a 0)) ν
  apply labPair_rect_law
  intro A B hA hB
  let F:=A.indicator (fun _=>(1:ℝ))
  let G:=B.indicator (fun _=>(1:ℝ))
  let U:=(fun a:LabTrajectory=>a 0) ⁻¹' A
  let V:=(fun a:LabTrajectory=>a 0) ⁻¹' B
  let C:=(fun a:LabTrajectory=>a (s+t)) ⁻¹' B
  let D:=(fun a:LabTrajectory=>a (t+s)) ⁻¹' A
  let d:=@clippedConditional _ MeasurableSpace.pi (labCurrentSigma S s) μ C
  let e:=@clippedConditional _ MeasurableSpace.pi (labCurrentSigma S t) ν D
  let P:=d ∘ labConstantTrajectory
  let Q:=e ∘ labConstantTrajectory
  have hF:Measurable F:=measurable_const.indicator hA
  have hG:Measurable G:=measurable_const.indicator hB
  have hC:MeasurableSet C:=hB.preimage (measurable_pi_apply (s+t))
  have hD:MeasurableSet D:=hA.preimage (measurable_pi_apply (t+s))
  have hU:MeasurableSet U:=hA.preimage (measurable_pi_apply 0)
  have hV:MeasurableSet V:=hB.preimage (measurable_pi_apply 0)
  have hUp:@MeasurableSet _ (labPast s) U:=hA.preimage (labPast_eval s 0 (zero_le _))
  have hVp:@MeasurableSet _ (labPast t) V:=hB.preimage (labPast_eval t 0 (zero_le _))
  obtain ⟨hP,hPd⟩:=labCurrent_factor S s d (@clippedConditional_measurable _ MeasurableSpace.pi (labCurrentSigma S s) μ C)
  obtain ⟨hQ,hQd⟩:=labCurrent_factor S t e (@clippedConditional_measurable _ MeasurableSpace.pi (labCurrentSigma S t) ν D)
  change Measurable P at hP
  change Measurable Q at hQ
  change ∀a:LabTrajectory,d a=P (a s) at hPd
  change ∀a:LabTrajectory,e a=Q (a t) at hQd
  have hDb:∀a,0≤d a∧d a≤1:=@clippedConditional_bounds _ MeasurableSpace.pi (labCurrentSigma S s) μ C
  have hEb:∀a,0≤e a∧e a≤1:=@clippedConditional_bounds _ MeasurableSpace.pi (labCurrentSigma S t) ν D
  have hPb:∀η,|P η|≤1:=fun η=>by change |d (labConstantTrajectory η)|≤1;rw [abs_of_nonneg (hDb _).1];exact (hDb _).2
  have hQb:∀η,|Q η|≤1:=fun η=>by change |e (labConstantTrajectory η)|≤1;rw [abs_of_nonneg (hEb _).1];exact (hEb _).2
  have h1:=labPastFuture_sandwich S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s (s+t) (by exact le_add_of_nonneg_right t.2) U hUp B hB
  change (∫a in U,d a ∂μ)=∫a in U,G (a (s+t)) ∂μ at h1
  have h1':(∫a,F (a 0)*d a ∂μ)=∫a,F (a 0)*G (a (s+t)) ∂μ:=by
    change (∫a,U.indicator (fun _=>(1:ℝ)) a*d a ∂μ)=∫a,U.indicator (fun _=>(1:ℝ)) a*G (a (s+t)) ∂μ
    rw [labIndicator_mul_eq U d,labIndicator_mul_eq U (fun a=>G (a (s+t))),integral_indicator hU,integral_indicator hU]
    exact h1
  simp_rw [hPd] at h1'
  have h2:=labPair_integral μ ν 0 s s 0 hs F P hF hP
  have hstat:=labMixtureStationaryPair_law S hS hSym ρ hρ hρ1 q hq hpos' L hL hZ 0 t s
  simp only [zero_add] at hstat
  have h3:=labPair_integral ν ν 0 s t (t+s) hstat P F hP hF
  have h4:=labConditional_weight S t ν D hD P hP 1 hPb
  change (∫a,e a*P (a t) ∂ν)=∫a,F (a (t+s))*P (a t) ∂ν at h4
  simp_rw [hQd] at h4
  have hsecond:=labMixtureStationaryPair_law S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s 0 t
  simp only [zero_add] at hsecond
  have h5:=hsecond.trans ht
  have h6:=labPair_integral_diagonal μ ν s (s+t) t 0 h5 (fun η=>P η*Q η) (hP.mul hQ)
  have h7:=labConditional_weight S s μ C hC Q hQ 1 hQb
  change (∫a,d a*Q (a s) ∂μ)=∫a,G (a (s+t))*Q (a s) ∂μ at h7
  simp_rw [hPd] at h7
  have h8:=labPair_integral μ ν s (s+t) t 0 h5 Q G hQ hG
  have h9:=labPastFuture_sandwich S hS hSym ρ hρ hρ1 q hq hpos' L hL hZ t (t+s) (by exact le_add_of_nonneg_right s.2) V hVp A hA
  change (∫a in V,e a ∂ν)=∫a in V,F (a (t+s)) ∂ν at h9
  have h9':(∫a,G (a 0)*e a ∂ν)=∫a,G (a 0)*F (a (t+s)) ∂ν:=by
    change (∫a,V.indicator (fun _=>(1:ℝ)) a*e a ∂ν)=∫a,V.indicator (fun _=>(1:ℝ)) a*F (a (t+s)) ∂ν
    rw [labIndicator_mul_eq V e,labIndicator_mul_eq V (fun a=>F (a (t+s))),integral_indicator hV,integral_indicator hV]
    exact h9
  simp_rw [hQd] at h9'
  change (∫a,F (a 0)*G (a (s+t)) ∂μ)=∫a,F (a (s+t))*G (a 0) ∂ν
  calc
    _ = ∫a,F (a 0)*P (a s) ∂μ := h1'.symm
    _ = ∫a,F (a s)*P (a 0) ∂ν := h2
    _ = ∫a,P (a 0)*F (a s) ∂ν := by simp only [mul_comm]
    _ = ∫a,P (a t)*F (a (t+s)) ∂ν := h3
    _ = ∫a,F (a (t+s))*P (a t) ∂ν := by simp only [mul_comm]
    _ = ∫a,Q (a t)*P (a t) ∂ν := h4.symm
    _ = ∫a,P (a t)*Q (a t) ∂ν := by simp only [mul_comm]
    _ = ∫a,P (a s)*Q (a s) ∂μ := h6.symm
    _ = ∫a,G (a (s+t))*Q (a s) ∂μ := h7
    _ = ∫a,Q (a s)*G (a (s+t)) ∂μ := by simp only [mul_comm]
    _ = ∫a,Q (a t)*G (a 0) ∂ν := h8
    _ = ∫a,G (a 0)*Q (a t) ∂ν := by simp only [mul_comm]
    _ = ∫a,G (a 0)*F (a (t+s)) ∂ν := h9'
    _ = _ := by simp only [add_comm t s,mul_comm]
#print axioms labIndicator_mul_eq
#print axioms labMixture_reversePairAdd
end
end ASEP1D
