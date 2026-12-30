import ASEP1DLabMixtureIntegralTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labResidual_weightFormula (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t u v:NNReal) (hst:s≤t) (R:ℤ) (F D:(ℤ→Bool)→ℝ) (hD:labPhysicalSupport R D) (hM:Measurable F) (hDM:Measurable D)
    (C J:ℝ) (hC:∀η,|F η|≤C) (hJ:∀η,|D η|≤J) (g:LabTrajectory→ℝ) (hg:Measurable g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*(F (a u)-F (a v)-labTrajectoryIntegral s t D a)∂labMixtureLaw S ρ hρ hρ1 p hp)=
      labMixtureWeightedMean S ρ hρ hρ1 p hp g F u-labMixtureWeightedMean S ρ hρ hρ1 p hp g F v-
      ∫r in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp g D r.toNNReal:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  have hi(w:NNReal):Integrable (fun a=>g a*F (a w)) μ:=Integrable.of_bound (hg.mul (hM.comp (measurable_pi_apply w))).stronglyMeasurable.aestronglyMeasurable (K*C) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgK _) (hC _) (abs_nonneg _) hK)
  have hTI:Measurable (labTrajectoryIntegral s t D):=(labTrajectoryIntegral_past s t hst D hDM).mono (labPast_le t) le_rfl
  have hI:Integrable (fun a=>g a*labTrajectoryIntegral s t D a) μ:=Integrable.of_bound (hg.mul hTI).stronglyMeasurable.aestronglyMeasurable (K*(J*((t:ℝ)-(s:ℝ)))) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgK _) (labTrajectoryIntegral_bound s t hst D J hJ _) (abs_nonneg _) hK)
  simp_rw [mul_sub]
  change (∫a,((fun a=>g a*F (a u))-(fun a=>g a*F (a v))) a-(g a*labTrajectoryIntegral s t D a)∂μ)=_
  rw [integral_sub ((hi u).sub (hi v)) hI]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi u) (hi v),labMixture_weightedTrajectoryIntegral S hS ρ hρ hρ1 p hp s t hst R D hD hDM J hJ g hg K hK hgK]
  rfl
theorem labForwardResidual_weightZero (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (g:LabTrajectory→ℝ) (hg:@Measurable _ _ (labPast s) _ g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*labForwardResidual S p R L F s t a∂labMixtureLaw S ρ hρ hρ1 p hp)=0:=by
  let D:=labEnvGenerator S p R L F
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  unfold labForwardResidual
  rw [labResidual_weightFormula S hS ρ hρ hρ1 p hp s t t s hst (R+2*L) F D
      (labEnvGenerator_support S p R L (by omega) hZ F hF) hM (labEnvGenerator_measurable S p R L F hM) C J hC
      (labEnvGenerator_bound S p hp R L hR (by omega) F C hC) g (hg.mono (labPast_le s) le_rfl) K hK hgK]
  exact sub_eq_zero.mpr (labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR (by omega) hZ F hF hM C hC s t hst g hg K hK hgK)
theorem labBackwardResidual_eventZero (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (A:Set LabTrajectory) (hA:@MeasurableSet _ (labFuture t) A):
    (∫a,A.indicator (fun _=>1) a*labBackwardResidual S p R L F s t a∂labMixtureLaw S ρ hρ hρ1 p hp)=0:=by
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  let D:=labEnvGenerator S q R L F
  let J:ℝ:=(∑z∈S,q z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  unfold labBackwardResidual
  rw [labResidual_weightFormula S hS ρ hρ hρ1 p hp s t s t hst (R+2*L) F D
      (labEnvGenerator_support S q R L (by omega) hZ F hF) hM (labEnvGenerator_measurable S q R L F hM) C J hC
      (labEnvGenerator_bound S q hq R L hR (by omega) F C hC) (A.indicator (fun _=>1))
      (measurable_const.indicator (labFuture_le t A hA)) 1 (by norm_num) (fun a=>by by_cases ha:a∈A<;>simp [ha])]
  exact sub_eq_zero.mpr (labMixtureBackward_naturalFutureDynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst A hA)
#print axioms labResidual_weightFormula
#print axioms labForwardResidual_weightZero
#print axioms labBackwardResidual_eventZero
end
end ASEP1D
