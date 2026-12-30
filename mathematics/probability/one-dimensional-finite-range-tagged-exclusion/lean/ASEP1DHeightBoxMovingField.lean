import ASEP1DHeightBoxCancellation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def heightMovingField (S V:Finset ℤ) (N:ℕ) (y:NNReal→ℝ) (t:NNReal) (u z:ℤ):ℝ:=
  labCurrentField S V (heightBoxWeight N (y t)) u z
theorem heightMovingField_lipschitz (S V:Finset ℤ) (N:ℕ) (y:NNReal→ℝ) (L:ℝ) (hL:0≤L)
    (hy:∀s t,|y s-y t|≤L*|(s:ℝ)-(t:ℝ)|) (s t:NNReal) (u z:ℤ):
    |heightMovingField S V N y s u z-heightMovingField S V N y t u z|≤(V.card:ℝ)*2*L/N*|(s:ℝ)-(t:ℝ)| := by
  unfold heightMovingField labCurrentField
  split_ifs with hz
  · unfold labCutArrowCoefficient
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑k∈V,|(heightBoxWeight N (y s) k-heightBoxWeight N (y t) k)*(jumpCurrent k u (u+z):ℝ)|:=by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        rw [sub_mul]
      _ ≤ ∑_k∈V,2*|y s-y t|/N:=by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (heightBoxWeight_timeLipschitz N (y s) (y t) k)
        rw [jumpCurrent_crossing_sign]
        split_ifs <;> norm_num
      _ ≤ _:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        have H:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hy s t) (by norm_num:0≤(2:ℝ))) (Nat.cast_nonneg (α:=ℝ) N)) (Nat.cast_nonneg (α:=ℝ) V.card)
        convert H using 1 <;> ring
  · rw [sub_self,abs_zero];positivity
theorem heightMovingField_measurable (S V:Finset ℤ) (N:ℕ) (y:NNReal→ℝ) (L:ℝ) (hL:0≤L)
    (hy:∀s t,|y s-y t|≤L*|(s:ℝ)-(t:ℝ)|) (u z:ℤ):
    Measurable (fun t=>heightMovingField S V N y t u z) := by
  let K:NNReal:=((V.card:ℝ)*2*L/N).toNNReal
  have hK:(K:ℝ)=(V.card:ℝ)*2*L/N:=Real.coe_toNNReal _ (by positivity)
  have hLip:LipschitzWith K (fun t=>heightMovingField S V N y t u z):=by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,NNReal.dist_eq,hK]
    exact heightMovingField_lipschitz S V N y L hL hy s t u z
  exact hLip.continuous.measurable
theorem heightMovingField_uniformBound (S V:Finset ℤ) (N:ℕ) (hN:0<N) (y:NNReal→ℝ)
    (hV:∀t,Finset.Icc ⌊y t⌋ (⌊y t⌋+(N:ℤ))⊆V) (t:NNReal) (u z:ℤ):
    |heightMovingField S V N y t u z|≤1 := by
  have h:=labCurrentField_bound S V (heightBoxWeight N (y t)) u z
  simp_rw [abs_of_nonneg (heightBoxWeight_nonneg N (y t) _)] at h
  rw [heightBoxWeight_mass N hN (y t) V (hV t)] at h
  exact h
#print axioms heightMovingField_lipschitz
#print axioms heightMovingField_measurable
#print axioms heightMovingField_uniformBound
end
end ASEP1D
