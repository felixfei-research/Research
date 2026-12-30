import ASEP1DLabConditionalFutureSets
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labMixture_reversePairShift (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (s t:NNReal) (hst:s≤t):
    Measure.map (fun a:LabTrajectory=>(a s,a t)) (labMixtureLaw S ρ hρ hρ1 p hp)=
       Measure.map (fun a:LabTrajectory=>(a (t-s),a 0)) (labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))) :=by
  have H:=labMixtureStationaryPair_law S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s 0 (t-s)
  rw [add_tsub_cancel_of_le hst,zero_add] at H
  exact H.trans (labMixture_reversePairGlobal S hS hSym ρ hρ hρ1 p hp hpos L hL hZ (t-s))
#print axioms labMixture_reversePairShift
end
end ASEP1D
