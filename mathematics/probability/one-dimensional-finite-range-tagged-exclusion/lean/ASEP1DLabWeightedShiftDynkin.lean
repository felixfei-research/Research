import ASEP1DLabMixtureMarkovMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem labMixtureWeightedMean_shiftDynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s a b:NNReal) (hab:a≤b) (g:LabTrajectory→ℝ)
    (hg:@Measurable _ _ (labPast s) _ g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    labMixtureWeightedMean S ρ hρ hρ1 p hp g F (s+b)-labMixtureWeightedMean S ρ hρ hρ1 p hp g F (s+a)=
      ∫v in (a:ℝ)..(b:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp g (labEnvGenerator S p R L F) (s+v.toNNReal):=by
  have hsa:s≤s+a:=le_add_of_nonneg_right (zero_le _)
  have hg0:=hg.mono (labPast_mono hsa) le_rfl
  have H:=labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC (s+a) (s+b) (add_le_add_left hab s) g hg0 K hK hgK
  rw [H,NNReal.coe_add,NNReal.coe_add]
  rw [←intervalIntegral.integral_comp_add_left (fun v:ℝ=>labMixtureWeightedMean S ρ hρ hρ1 p hp g (labEnvGenerator S p R L F) v.toNNReal) (s:ℝ)]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv0:0≤v:=by
    have he:v∈Set.Icc (a:ℝ) (b:ℝ):=by simpa [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hab)] using hv
    exact a.2.trans he.1
  dsimp only

  congr 1
  apply NNReal.eq
  change ((Real.toNNReal ((s:ℝ)+v):NNReal):ℝ)=((s+Real.toNNReal v:NNReal):ℝ)
  calc
    _=(s:ℝ)+v:=Real.coe_toNNReal _ (add_nonneg s.2 hv0)
    _=_:=by rw [NNReal.coe_add,Real.coe_toNNReal _ hv0]
#print axioms labMixtureWeightedMean_shiftDynkin
end
end ASEP1D
