import ASEP1DLabEnvIntegralContinuous
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 800000
theorem labSymmetric_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |∫v in (0:ℝ)..(t:ℝ),labEnvGenerator S (lineSymRate p) R L F (actualLabOccupation S a v.toNNReal)|}≤
      ENNReal.ofReal (12*(T:ℝ)*(∫η,labArrowSquare S p R L F η∂palmMeasure ρ hρ hρ1)/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=labMixtureLaw S ρ hρ hρ1 p hp
  let q:=reversedLineRate p
  let D:=labEnvGenerator S p R L F
  let E:=labEnvGenerator S q R L F
  let G:=labEnvGenerator S (lineSymRate p) R L F
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hD:Measurable D:=labEnvGenerator_measurable S p R L F hM
  have hE:Measurable E:=labEnvGenerator_measurable S q R L F hM
  have hG:Measurable G:=labEnvGenerator_measurable S (lineSymRate p) R L F hM
  have hJ:∀η,|D η|≤J:=labEnvGenerator_bound S p hp R L hR (by omega) F C hC
  have hJE:∀η,|E η|≤J:=by
    intro η
    have H:=labEnvGenerator_bound S q (fun z=>hp (-z)) R L hR (by omega) F C hC η
    rw [show ∑z∈S,q z=∑z∈S,p z from reversedLineRate_sum S hSym p] at H
    exact H
  have hJG:∀η,|G η|≤J:=by intro η;unfold G;rw [labEnvGenerator_symRate,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];exact (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr ((abs_add_le _ _).trans (by linarith [hJ η,hJE η]))
  let A:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show A.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  let U:=fun (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>∫v in (0:ℝ)..(t:ℝ),G (actualLabOccupation S a v.toNNReal)
  let B:={a:LabTrajectory|∃n:ℕ,ε < |(labTrajectoryIntegral 0 (times n).1 D a+labTrajectoryIntegral 0 (times n).1 E a)/2|}
  have hB:MeasurableSet B:=by
    unfold B
    have hm(W:(ℤ→Bool)→ℝ)(hW:Measurable W)(n:ℕ):Measurable (labTrajectoryIntegral 0 (times n).1 W):=(labTrajectoryIntegral_past 0 (times n).1 (zero_le _) W hW).mono (labPast_le _) le_rfl
    have hEq:{a:LabTrajectory|∃n:ℕ,ε < |(labTrajectoryIntegral 0 (times n).1 D a+labTrajectoryIntegral 0 (times n).1 E a)/2|}=⋃n:ℕ,{a:LabTrajectory|ε < |(labTrajectoryIntegral 0 (times n).1 D a+labTrajectoryIntegral 0 (times n).1 E a)/2|}:=by ext a;simp
    rw [hEq]
    exact MeasurableSet.iUnion fun n=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (((hm D hD n).add (hm E hE n)).div_const 2))
  have hAE:∀ᵐa∂μ,∀n:ℕ,labTrajectoryIntegral 0 (times n).1 D (labTrajectory S a)=∫v in (0:ℝ)..(times n).1,D (actualLabOccupation S a v.toNNReal):=by
    rw [ae_all_iff];intro n
    exact labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp 0 (times n).1 (zero_le _) (R+2*L) D (labEnvGenerator_support S p R L (by omega) hZ F hF) hD J hJ
  have hBE:∀ᵐa∂μ,∀n:ℕ,labTrajectoryIntegral 0 (times n).1 E (labTrajectory S a)=∫v in (0:ℝ)..(times n).1,E (actualLabOccupation S a v.toNNReal):=by
    rw [ae_all_iff];intro n
    exact labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp 0 (times n).1 (zero_le _) (R+2*L) E (labEnvGenerator_support S q R L (by omega) hZ F hF) hE J hJE
  have hInc:∀ᵐa∂μ,(∃t:NNReal,t≤T∧ε < |U t a|)→labTrajectory S a∈B:=by
    filter_upwards [hAE,hBE] with a ha hb H
    have hC':Continuous (fun r:ℝ=>U r.toNNReal a):=labEnvIntegral_continuous S G hG J hJG a
    have hR':∀r:ℝ,0≤r→Tendsto (fun v:ℝ=>U v.toNNReal a) (𝓝[≥] r) (𝓝 (U r.toNNReal a)):=fun r hr=>(hC'.continuousAt (x:=r)).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht,h⟩:=(actualPalmDenseMaximalTimesHit U a T ε hR').mp H
    rw [he] at ht
    obtain ⟨n,rfl⟩:=ht
    refine ⟨n,?_⟩
    rw [ha n,hb n]
    let f:=fun v:NNReal=>D (actualLabOccupation S a v)
    let g:=fun v:NNReal=>E (actualLabOccupation S a v)
    have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
    have hState:=(actualLabOccupation_jointMeasurable S).comp hMap
    change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
    have hfM:Measurable f:=hD.comp hState
    have hgM:Measurable g:=hE.comp hState
    have hf:=boundedTime_intervalIntegrable f hfM J (fun v=>hJ (actualLabOccupation S a v)) 0 (times n).1
    have hg:=boundedTime_intervalIntegrable g hgM J (fun v=>hJE (actualLabOccupation S a v)) 0 (times n).1
    simp only [NNReal.coe_zero] at hf hg
    change IntervalIntegrable (fun v:ℝ=>D (actualLabOccupation S a v.toNNReal)) volume 0 ((times n).1:ℝ) at hf
    change IntervalIntegrable (fun v:ℝ=>E (actualLabOccupation S a v.toNNReal)) volume 0 ((times n).1:ℝ) at hg
    unfold U at h
    simp_rw [show ∀η,G η=(D η+E η)/2 from labEnvGenerator_symRate S p R L F,intervalIntegral.integral_div,intervalIntegral.integral_add hf hg] at h
    exact h
  have hμ:μ {a|∃t:NNReal,t≤T∧ε < |U t a|}≤μ (labTrajectory S ⁻¹' B):=measure_mono_ae hInc
  have hDom:ENNReal.ofReal ρ*μ (labTrajectory S ⁻¹' B)≤ν B:=by
    have H:=particleLabLaw_dominated S ρ hρ hρ1 p hp B
    rw [Measure.smul_apply,Measure.map_apply (labTrajectory_measurable S) hB,smul_eq_mul] at H
    exact H
  exact ((mul_le_mul_left' hμ _).trans hDom).trans (labSymmetric_countableMaximal S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC T ε hε times)
#print axioms labSymmetric_physicalMaximal
end
end ASEP1D
