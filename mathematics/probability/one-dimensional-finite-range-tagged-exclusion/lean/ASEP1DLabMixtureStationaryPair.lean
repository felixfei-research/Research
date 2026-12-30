import ASEP1DLabShiftGlobalZero
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem labMixtureStationaryPair_cylinder (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s r t:NNReal) (G:(ℤ→Bool)→ℝ) (hGM:Measurable G) (K:ℝ) (hK:0≤K) (hG:∀η,|G η|≤K)
    (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport (ambientRadius L n) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫a,G (a s)*F (a (s+t)) ∂labMixtureLaw S ρ hρ hρ1 p hp)=
      ∫a,G (a r)*F (a (r+t)) ∂labMixtureLaw S ρ hρ hρ1 p hp:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let g:=fun (a:LabTrajectory)=>G (a s)
  let h:=fun (a:LabTrajectory)=>G (a r)
  have hg:@Measurable _ _ (labPast s) _ g:=hGM.comp (labPast_eval s s le_rfl)
  have hh:@Measurable _ _ (labPast r) _ h:=hGM.comp (labPast_eval r r le_rfl)
  have h0:∀m:ℕ,∀H:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L m) H→Measurable H→∀E:ℝ,(∀η,|H η|≤E)→labShiftDifference S ρ hρ hρ1 p hp s r g h H 0=0:=by
    intro m H hs hHM E hHE
    unfold labShiftDifference labMixtureWeightedMean
    simp only [add_zero]
    change (∫a,(G (a s)*H (a s)) ∂μ)-(∫a,(G (a r)*H (a r)) ∂μ)=0
    have hsm:Measurable (fun a:LabTrajectory=>a s):=measurable_pi_apply s
    have hrm:Measurable (fun a:LabTrajectory=>a r):=measurable_pi_apply r
    have hGH:Measurable (fun η=>G η*H η):=hGM.mul hHM
    rw [←integral_map hsm.aemeasurable hGH.aestronglyMeasurable,←integral_map hrm.aemeasurable hGH.aestronglyMeasurable,
      labMixture_stationary S hS hSym ρ hρ hρ1 p hp hpos s,labMixture_stationary S hS hSym ρ hρ hρ1 p hp hpos r,sub_self]
  have H:=labShiftDifference_globalZero S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s r 0 t (zero_le _) g h hg hh K hK (fun a=>hG _) (fun a=>hG _) h0 n F hF hM C hC
  exact sub_eq_zero.mp H
#print axioms labMixtureStationaryPair_cylinder
end
end ASEP1D
