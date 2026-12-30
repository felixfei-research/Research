import ASEP1DLabTrajectoryIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labTrajectoryIntegral_bound (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (a:LabTrajectory):
    |labTrajectoryIntegral s t F a|≤C*((t:ℝ)-(s:ℝ)):=by
  let K:=C*((t:ℝ)-(s:ℝ))
  have H:∀n,|labQuadIntegral s t n F a|≤K:=by
    intro n
    unfold labQuadIntegral
    rw [←Real.norm_eq_abs]
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(s:ℝ)) (b:=(t:ℝ)) (C:=C) (f:=labQuadValue s t n F a) (fun v _=>by rw [Real.norm_eq_abs];exact hC _)
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at H
    exact H
  have hl:∀ᶠn:ℕ in atTop,-K≤labQuadIntegral s t n F a:=Eventually.of_forall fun n=>(abs_le.mp (H n)).1
  have hu:∀ᶠn:ℕ in atTop,labQuadIntegral s t n F a≤K:=Eventually.of_forall fun n=>(abs_le.mp (H n)).2
  unfold labTrajectoryIntegral
  apply abs_le.mpr
  constructor
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le hu)
    intro b hb
    exact (hl.and hb).exists.elim fun n hn=>hn.1.trans hn.2
  · exact limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le hu
theorem labTrajectoryIntegral_particleAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,labTrajectoryIntegral s t F (labTrajectory S a)=
      ∫v in (s:ℝ)..(t:ℝ),F (actualLabOccupation S a v.toNNReal):=by
  filter_upwards [actualLabCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF] with a ha
  apply labTrajectoryIntegral_exact s t hst F hM C hC
  exact ha.2
theorem labTrajectoryIntegral_holeAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,labTrajectoryIntegral s t F (holeLabTrajectory S a)=
      ∫v in (s:ℝ)..(t:ℝ),F (labComplement (actualLabOccupation S a v.toNNReal)):=by
  let G:=F∘labComplement
  filter_upwards [actualLabCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R G (labComplement_support R F hF)] with a ha
  apply labTrajectoryIntegral_exact s t hst F hM C hC
  exact ha.2
#print axioms labTrajectoryIntegral_bound
#print axioms labTrajectoryIntegral_particleAE
#print axioms labTrajectoryIntegral_holeAE
end
end ASEP1D
