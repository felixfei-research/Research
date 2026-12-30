import ASEP1DActualRankVanishingMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lineJumpRange_isometry (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal)
    (K:LineJumpL2 ρ hρ hρ1 S→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp)
    (hK:∀F:LineCylinderSpace,K (lineJumpVector m ρ hρ hρ1 S hS p L hZ F)=lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T)
    (j:LineJumpL2 ρ hρ hρ1 S) (hj:j∈(LinearMap.range (lineJumpLinear m ρ hρ hρ1 S hS p L hZ)).topologicalClosure):
    ‖K j‖=Real.sqrt (T:ℝ)*‖j‖:=by
  let A:=lineJumpLinear m ρ hρ hρ1 S hS p L hZ
  let C:Set (LineJumpL2 ρ hρ hρ1 S):={j|‖K j‖=Real.sqrt (T:ℝ)*‖j‖}
  have hC:IsClosed C:=isClosed_eq K.continuous.norm (continuous_const.mul continuous_norm)
  apply closure_minimal _ hC hj
  intro a ha
  obtain ⟨F,rfl⟩:=LinearMap.mem_range.mp ha
  change ‖K (lineJumpVector m ρ hρ hρ1 S hS p L hZ F)‖=_
  rw [hK]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [lineDynkinL2_normSq m S hS ρ hρ hρ1 p hp hpos L hL hZ F T,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
  rfl
#print axioms lineJumpRange_isometry
end
end ASEP1D
