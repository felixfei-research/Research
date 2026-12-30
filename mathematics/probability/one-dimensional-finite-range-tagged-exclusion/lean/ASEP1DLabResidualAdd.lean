import ASEP1DLabTrajectoryIntegralAdd
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labForwardResidual_addAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t u:NNReal) (hst:s≤t) (htu:t≤u) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∀ᵐa∂labMixtureLaw S ρ hρ hρ1 p hp,
      labForwardResidual S p R L F s t a+labForwardResidual S p R L F t u a=labForwardResidual S p R L F s u a:=by
  let D:=labEnvGenerator S p R L F
  let J:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  filter_upwards [labTrajectoryIntegral_addAE S hS ρ hρ hρ1 p hp s t u hst htu (R+2*L) D (labEnvGenerator_support S p R L hL hZ F hF) (labEnvGenerator_measurable S p R L F hM) J (labEnvGenerator_bound S p hp R L hR hL F C hC)] with a ha
  unfold labForwardResidual
  change labTrajectoryIntegral s t D a+labTrajectoryIntegral t u D a=labTrajectoryIntegral s u D a at ha
  unfold D at ha
  linarith
theorem labBackwardResidual_addAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t u:NNReal) (hst:s≤t) (htu:t≤u) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∀ᵐa∂labMixtureLaw S ρ hρ hρ1 p hp,
      labBackwardResidual S p R L F s t a+labBackwardResidual S p R L F t u a=labBackwardResidual S p R L F s u a:=by
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  let D:=labEnvGenerator S q R L F
  let J:ℝ:=(∑z∈S,q z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  filter_upwards [labTrajectoryIntegral_addAE S hS ρ hρ hρ1 p hp s t u hst htu (R+2*L) D (labEnvGenerator_support S q R L hL hZ F hF) (labEnvGenerator_measurable S q R L F hM) J (labEnvGenerator_bound S q hq R L hR hL F C hC)] with a ha
  unfold labBackwardResidual
  change labTrajectoryIntegral s t D a+labTrajectoryIntegral t u D a=labTrajectoryIntegral s u D a at ha
  unfold D q at ha
  linarith
theorem labForwardResidual_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (a:LabTrajectory):
    |labForwardResidual S p R L F s t a|≤2*C+((∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C))*((t:ℝ)-(s:ℝ)):=by
  unfold labForwardResidual
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (abs_sub _ _).trans (by linarith [hC (a t),hC (a s)])
  · exact labTrajectoryIntegral_bound s t hst _ _ (labEnvGenerator_bound S p hp R L hR hL F C hC) a
theorem labBackwardResidual_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (R L:ℤ) (hR:0≤R) (hL:0≤L)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (a:LabTrajectory):
    |labBackwardResidual S p R L F s t a|≤2*C+((∑z∈S,reversedLineRate p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C))*((t:ℝ)-(s:ℝ)):=by
  unfold labBackwardResidual
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact (abs_sub _ _).trans (by linarith [hC (a t),hC (a s)])
  · exact labTrajectoryIntegral_bound s t hst _ _ (labEnvGenerator_bound S (reversedLineRate p) (fun z=>hp (-z)) R L hR hL F C hC) a
#print axioms labForwardResidual_addAE
#print axioms labBackwardResidual_addAE
#print axioms labForwardResidual_bound
#print axioms labBackwardResidual_bound
end
end ASEP1D
