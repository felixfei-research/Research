import ASEP1DLineCylinderCopyAverage
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineCylinderCopyAverage_dual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S) (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z)
    (F:LineCylinderSpace) (V:Finset ℤ) (R n:ℕ) (hn:0<n):
    ∃C:ℝ,0≤C∧∀G:LineCylinderSpace,
      |inner ℝ (lineCylinderToLp ρ hρ hρ1 (F-lineCylinderCopyAverage F V R n)) (lineCylinderToLp ρ hρ hρ1 G)|
        ≤C*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖:=by
  let A:=lineCylinderToLp ρ hρ hρ1
  let c:=fun i:ℕ=>(V.card:ℝ)*(2*|(lineCopyShift R i:ℝ)| * Real.sqrt (2/δ))*‖A F‖
  refine ⟨(n:ℝ)⁻¹*(∑i∈Finset.range n,c i),by positivity,?_⟩
  intro G
  let J:=lineJumpVector true ρ hρ hρ1 S hS p L hZ G
  have h1(i:ℕ):|inner ℝ (A (F-lineCylinderCopy F V R i)) (A G)|≤c i*‖J‖:=by
    change |inner ℝ (A (F-lineCylinderPerm F (lineSwapWord (lineCopyShift R i) V.toList))) (A G)|≤_
    apply (lineCylinderPerm_dual ρ hρ hρ1 F G _).trans
    have H:=lineSwapWord_energy ρ hρ hρ1 G (Real.sqrt (2/δ)*‖J‖) (by positivity)
      (compressedNeighbor_distanceEnergy ρ hρ hρ1 S hS p hp L hZ δ hδ hmem hlow G) (lineCopyShift R i) V.toList
    simp only [Finset.length_toList,Int.cast_abs] at H
    apply (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq
    unfold c
    ring
  have hnr:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have he:F-lineCylinderCopyAverage F V R n=(n:ℝ)⁻¹ •∑i∈Finset.range n,(F-lineCylinderCopy F V R i):=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,smul_sub]
    unfold lineCylinderCopyAverage
    rw [←Nat.cast_smul_eq_nsmul ℝ n F,smul_smul,inv_mul_cancel₀ hnr,one_smul]
  change |inner ℝ (A (F-lineCylinderCopyAverage F V R n)) (A G)|≤_
  rw [he,map_smul,real_inner_smul_left,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(n:ℝ)⁻¹),map_sum,sum_inner]
  change _≤((n:ℝ)⁻¹*∑i∈Finset.range n,c i)*‖J‖
  have HH:|∑i∈Finset.range n,inner ℝ (A (F-lineCylinderCopy F V R i)) (A G)|≤(∑i∈Finset.range n,c i)*‖J‖:=by
    rw [Finset.sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>h1 i)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left HH (by positivity)
#print axioms lineCylinderCopyAverage_dual
end
end ASEP1D
