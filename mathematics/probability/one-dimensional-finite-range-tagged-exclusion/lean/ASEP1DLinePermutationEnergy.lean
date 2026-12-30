import ASEP1DLineCylinderPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def linePermDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (e:Equiv.Perm ℤ):ℝ:=
  ‖lineCylinderToLp ρ hρ hρ1 (lineCylinderPerm F e-F)‖
theorem linePermDistance_mul (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (e f:Equiv.Perm ℤ):
    linePermDistance ρ hρ hρ1 F (e*f)≤linePermDistance ρ hρ hρ1 F e+linePermDistance ρ hρ hρ1 F f:=by
  let A:=lineCylinderToLp ρ hρ hρ1
  unfold linePermDistance
  have H:lineCylinderPerm F (e*f)-F=lineCylinderPerm (lineCylinderPerm F f-F) e+(lineCylinderPerm F e-F):=by
    rw [lineCylinderPerm_sub,lineCylinderPerm_mul];abel
  rw [H,map_add]
  apply (norm_add_le _ _).trans
  rw [lineCylinderPerm_norm]
  exact le_of_eq (add_comm _ _)
theorem compressedNeighbor_distanceEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ, (|z|=1∨|z|=2)→z∈S)
    (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z) (F:LineCylinderSpace) (i:ℤ):
    linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+1))
      ≤Real.sqrt (2/δ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖:=by
  let V:=lineJumpVector true ρ hρ hρ1 S hS p L hZ F
  let d:=linePermDistance ρ hρ hρ1 F (Equiv.swap i (i+1))
  have H:=compressedNeighbor_energy ρ hρ hρ1 S hS p hp L hZ δ hδ hmem hlow F i
  have he:d^2=∫η,(F.1 (η∘Equiv.swap i (i+1))-F.1 η)^2∂palmMeasure ρ hρ hρ1:=by
    unfold d linePermDistance
    rw [lineCylinderLp_normSq]
    rfl
  rw [←he] at H
  have h1:d^2≤2/δ*‖V‖^2:=by rw [div_mul_eq_mul_div,le_div_iff₀ hδ];nlinarith
  have he2:(Real.sqrt (2/δ)*‖V‖)^2=2/δ*‖V‖^2:=by rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [←he2] at h1
  change d≤Real.sqrt (2/δ)*‖V‖
  have hd:0≤d:=norm_nonneg _
  nlinarith [Real.sqrt_nonneg (2/δ),norm_nonneg V,mul_nonneg (Real.sqrt_nonneg (2/δ)) (norm_nonneg V)]
#print axioms linePermDistance_mul
#print axioms compressedNeighbor_distanceEnergy
end
end ASEP1D
