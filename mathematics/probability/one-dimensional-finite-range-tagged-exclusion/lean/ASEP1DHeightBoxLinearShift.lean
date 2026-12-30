import ASEP1DHeightBoxDerivative
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightBox_weightedBound (D:Finset ℤ) (f g ξ:ℤ→ℝ) (hξ:∀k,|ξ k|≤1):
    |(∑k∈D,f k*ξ k)-(∑k∈D,g k*ξ k)|≤∑k∈D,|f k-g k| := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [←sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hξ k)
theorem heightBox_weightedShift (N:ℕ) (hN:0<N) (y:ℝ) (D:Finset ℤ) (z:ℤ) (ξ:ℤ→ℝ) (hξ:∀k,|ξ k|≤1)
    (hD:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D)
    (hD':Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D.map (heightShiftEmbedding z)):
    |(∑u∈D,heightBoxWeight N y u*ξ (u+z))-(∑u∈D,heightBoxWeight N y u*ξ u)|≤2*z.natAbs/(N:ℝ) := by
  let C:=Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))
  let f:=fun k=>heightBoxWeight N y k*ξ k
  have H1:∑k∈C,f k=∑k∈D,f k:=Finset.sum_subset hD (fun k _ hk=>by simp [f,heightBoxWeight_support N y k hk])
  have H2:∑k∈C,f k=∑k∈D.map (heightShiftEmbedding z),f k:=Finset.sum_subset hD' (fun k _ hk=>by simp [f,heightBoxWeight_support N y k hk])
  rw [Finset.sum_map] at H2
  have he:(∑k∈D,heightBoxWeight N y k*ξ k)=∑k∈D,heightBoxWeight N y (k+z)*ξ (k+z):=H1.symm.trans H2
  rw [he]
  apply (heightBox_weightedBound D (heightBoxWeight N y) (fun k=>heightBoxWeight N y (k+z)) (fun k=>ξ (k+z)) (fun k=>hξ _)).trans
  exact heightBoxWeight_shiftVariation N hN y D z
theorem heightBox_weightedDerivative (N:ℕ) (hN:0<N) (y:ℝ) (D:Finset ℤ) (ξ:ℤ→ℝ) (hξ:∀k,|ξ k|≤1):
    |(∑u∈D,heightBoxWeight N y u*ξ u)-(∑u∈D,heightBoxDerivativeWeight N y u*ξ u)|≤2/(N:ℝ):=
  (heightBox_weightedBound D _ _ ξ hξ).trans (heightBoxDerivative_differenceMass N hN y D)
#print axioms heightBox_weightedShift
#print axioms heightBox_weightedDerivative
end
end ASEP1D
