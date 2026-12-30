import ASEP1DLabTwoSidedResidualMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labMixture_ae_transfer (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (P:LabTrajectory→Prop) (hP:MeasurableSet {a|P a})
    (h1:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,P (labTrajectory S a))
    (h2:∀ᵐa∂pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)),P (holeLabTrajectory S a)):
    ∀ᵐa∂labMixtureLaw S ρ hρ hρ1 p hp,P a:=by
  unfold labMixtureLaw
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_map_iff (labTrajectory_measurable S).aemeasurable hP).mpr h1) _,Measure.ae_smul_measure ((ae_map_iff (holeLabTrajectory_measurable S).aemeasurable hP).mpr h2) _⟩
theorem labTrajectoryIntegral_addAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t u:NNReal) (hst:s≤t) (htu:t≤u) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∀ᵐa∂labMixtureLaw S ρ hρ hρ1 p hp,
      labTrajectoryIntegral s t F a+labTrajectoryIntegral t u F a=labTrajectoryIntegral s u F a:=by
  have hsu:=hst.trans htu
  have hMeas(x y:NNReal)(hxy:x≤y):Measurable (labTrajectoryIntegral x y F):=(labTrajectoryIntegral_past x y hxy F hM).mono (labPast_le y) le_rfl
  apply labMixture_ae_transfer S ρ hρ hρ1 p hp
  · exact measurableSet_eq_fun ((hMeas s t hst).add (hMeas t u htu)) (hMeas s u hsu)
  · filter_upwards [labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp s t hst R F hF hM C hC,
      labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp t u htu R F hF hM C hC,
      labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp s u hsu R F hF hM C hC] with a h1 h2 h3
    rw [h1,h2,h3]
    let G:=fun v:NNReal=>F (actualLabOccupation S a v)
    have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
    have hState:= (actualLabOccupation_jointMeasurable S).comp hMap
    change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
    have hG:Measurable G:=hM.comp hState
    exact intervalIntegral.integral_add_adjacent_intervals
      (boundedTime_intervalIntegrable G hG C (fun v=>hC _) _ _)
      (boundedTime_intervalIntegrable G hG C (fun v=>hC _) _ _)
  · let q:=reversedLineRate p
    have hr:0<1-ρ:=by linarith
    have hr1:1-ρ<1:=by linarith
    have hq:∀z,0≤q z:=fun z=>hp (-z)
    filter_upwards [labTrajectoryIntegral_holeAE S hS (1-ρ) hr hr1 q hq s t hst R F hF hM C hC,
      labTrajectoryIntegral_holeAE S hS (1-ρ) hr hr1 q hq t u htu R F hF hM C hC,
      labTrajectoryIntegral_holeAE S hS (1-ρ) hr hr1 q hq s u hsu R F hF hM C hC] with a h1 h2 h3
    rw [h1,h2,h3]
    let G:=fun v:NNReal=>F (labComplement (actualLabOccupation S a v))
    have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
    have hState:= (actualLabOccupation_jointMeasurable S).comp hMap
    change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
    have hG:Measurable G:=(hM.comp labComplement_measurable).comp hState
    exact intervalIntegral.integral_add_adjacent_intervals
      (boundedTime_intervalIntegrable G hG C (fun v=>hC _) _ _)
      (boundedTime_intervalIntegrable G hG C (fun v=>hC _) _ _)
#print axioms labMixture_ae_transfer
#print axioms labTrajectoryIntegral_addAE
end
end ASEP1D
