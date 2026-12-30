import ASEP1DLabWeightedShiftDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def labShiftDifference (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s r:NNReal) (g h:LabTrajectory→ℝ) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  labMixtureWeightedMean S ρ hρ hρ1 p hp g F (s+t)-labMixtureWeightedMean S ρ hρ hρ1 p hp h F (r+t)
theorem labShiftDifference_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s r:NNReal) (g h:LabTrajectory→ℝ) (hg:Measurable g) (hh:Measurable h) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Measurable (labShiftDifference S ρ hρ hρ1 p hp s r g h F):=by
  unfold labShiftDifference
  exact ((labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp g hg K hK hgK F hF C hC).comp (measurable_const.add measurable_id)).sub
    ((labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp h hh K hK hhK F hF C hC).comp (measurable_const.add measurable_id))
theorem labShiftDifference_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s r:NNReal) (g h:LabTrajectory→ℝ) (K:ℝ) (hK:0≤K)
    (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |labShiftDifference S ρ hρ hρ1 p hp s r g h F t|≤2*K*C:=by
  unfold labShiftDifference
  exact (abs_sub _ _).trans (by linarith [labMixtureWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK F C hC (s+t),labMixtureWeightedMean_bound S ρ hρ hρ1 p hp h K hK hhK F C hC (r+t)])
theorem labShiftDifference_Dynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s r a b:NNReal) (hab:a≤b) (g h:LabTrajectory→ℝ)
    (hg:@Measurable _ _ (labPast s) _ g)
    (hh:@Measurable _ _ (labPast r) _ h)
    (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K):
    labShiftDifference S ρ hρ hρ1 p hp s r g h F b-labShiftDifference S ρ hρ hρ1 p hp s r g h F a=
      ∫v in (a:ℝ)..(b:ℝ),labShiftDifference S ρ hρ hρ1 p hp s r g h (labEnvGenerator S p R L F) v.toNNReal:=by
  let G:=labEnvGenerator S p R L F
  let E:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hGE:∀η,|G η|≤E:=labEnvGenerator_bound S p hp R L hR hL F C hC
  have hGM:Measurable G:=labEnvGenerator_measurable S p R L F hM
  have H1:=labMixtureWeightedMean_shiftDynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s a b hab g hg K hK hgK
  have H2:=labMixtureWeightedMean_shiftDynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC r a b hab h hh K hK hhK
  have hI1:=boundedTime_intervalIntegrable (fun t=>labMixtureWeightedMean S ρ hρ hρ1 p hp g G (s+t))
    ((labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp g (hg.mono (labPast_le s) le_rfl) K hK hgK G hGM E hGE).comp (measurable_const.add measurable_id)) (K*E)
    (fun v=>labMixtureWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK G E hGE (s+v)) a b
  have hI2:=boundedTime_intervalIntegrable (fun t=>labMixtureWeightedMean S ρ hρ hρ1 p hp h G (r+t))
    ((labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp h (hh.mono (labPast_le r) le_rfl) K hK hhK G hGM E hGE).comp (measurable_const.add measurable_id)) (K*E)
    (fun v=>labMixtureWeightedMean_bound S ρ hρ hρ1 p hp h K hK hhK G E hGE (r+v)) a b
  unfold labShiftDifference
  rw [intervalIntegral.integral_sub hI1 hI2]
  linarith
#print axioms labShiftDifference_measurable
#print axioms labShiftDifference_bound
#print axioms labShiftDifference_Dynkin
end
end ASEP1D
