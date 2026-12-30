import ASEP1DPhysicalCompressedSwap
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem compressedNeighbor_energy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ, (|z|=1∨|z|=2)→z∈S)
    (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z) (F:LineCylinderSpace) (i:ℤ):
    δ*(∫η,(F.1 (η∘Equiv.swap i (i+1))-F.1 η)^2∂palmMeasure ρ hρ hρ1)
      ≤2*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2:=by
  let u:=unsqueeze i
  let v:=unsqueeze (i+1)
  have hz:|v-u|=1∨|v-u|=2:=by
    rcases compressedNeighbor_distance i with h|h <;> change v-u=_ at h <;> rw [h] <;> norm_num
  have hzn:|u-v|=1∨|u-v|=2:=by rw [←abs_neg,neg_sub];exact hz
  let V:=lineJumpVector true ρ hρ hρ1 S hS p L hZ F
  have H (a z:ℤ) (h:|z|=1∨|z|=2):
      δ*(∫η,(F.1 (markedArrowUpdate a z η)-F.1 η)^2∂palmMeasure ρ hρ hρ1)≤‖V‖^2:=by
    have hn:0≤∫η,(F.1 (markedArrowUpdate a z η)-F.1 η)^2∂palmMeasure ρ hρ hρ1:=integral_nonneg fun _=>sq_nonneg _
    apply (mul_le_mul_of_nonneg_right (hlow z h) hn).trans
    have hC:=lineJumpCoord_normSq true ρ hρ hρ1 p hp F a z
    simp only [if_true] at hC
    rw [←hC]
    have hB:=lp.norm_apply_le_norm (by norm_num:(2:ENNReal)≠0) V (⟨z,hmem z h⟩,a)
    change ‖lineJumpCoord true ρ hρ hρ1 p F a z‖≤‖V‖ at hB
    nlinarith [norm_nonneg (lineJumpCoord true ρ hρ hρ1 p F a z),norm_nonneg V]
  have hi(a z:ℤ):Integrable (fun η=>(F.1 (markedArrowUpdate a z η)-F.1 η)^2) (palmMeasure ρ hρ hρ1):=by
    obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
    exact boundedDifference_square_integrable ρ hρ hρ1 _ hM C hC _ _ (markedArrowUpdate_measurable a z) measurable_id
  have hEq:(fun η=>(F.1 (η∘Equiv.swap i (i+1))-F.1 η)^2)=fun η=>(F.1 (markedArrowUpdate u (v-u) η)-F.1 η)^2+(F.1 (markedArrowUpdate v (u-v) η)-F.1 η)^2:=by
    funext η;exact compressedNeighbor_square i F.1 η
  rw [hEq,integral_add (hi u (v-u)) (hi v (u-v)),mul_add]
  have H1:=H u (v-u) hz
  have H2:=H v (u-v) hzn
  change δ* _+δ* _≤2*‖V‖^2
  linarith
#print axioms compressedNeighbor_energy
end
end ASEP1D
