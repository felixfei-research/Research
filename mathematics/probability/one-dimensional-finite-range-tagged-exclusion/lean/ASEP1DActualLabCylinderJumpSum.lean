import ASEP1DActualLabCylinderPath
import ASEP1DAmbientCylinderJumpSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualLabCylinderJumpTimes (S:Finset ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):Set NNReal:=
  {v|v≤t∧localHasJump (actualLabCylinder S F a) v}
theorem actualLabCylinderJumpTimes_finiteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,(actualLabCylinderJumpTimes S F a t).Finite:=by
  filter_upwards [actualLabCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF] with a hreg
  intro t
  exact localJumps_finite _ (fun v hv=>by obtain ⟨l,hl,h⟩:=hreg.1 v hv;exact ⟨l,hl,_,h⟩) hreg.2 t
theorem actualLabCylinderJumpSumAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→∀hf:(actualLabCylinderJumpTimes S F a t).Finite,
      actualLabCylinder S F a t-actualLabCylinder S F a s=
        ∑v∈hf.toFinset,if s<v∧v≤t then actualLabCylinder S F a v-labCylinderBefore S F a v else 0:=by
  filter_upwards [actualLabCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF] with a hreg
  intro s t hst hf
  rw [realFiniteJumpSum _ s t hst hf.toFinset (fun v hv=>⟨_,hreg.1 v hv⟩) hreg.2 (fun v hv h=>(Set.Finite.mem_toFinset hf).mpr ⟨hv,h⟩)]
  apply Finset.sum_congr rfl
  intro v hv;split_ifs with h
  · rw [localLeftValue_eq _ _ (hreg.1 v (pos_of_gt h.1))]
  · rfl
#print axioms actualLabCylinderJumpTimes_finiteAE
#print axioms actualLabCylinderJumpSumAE
end
end ASEP1D
