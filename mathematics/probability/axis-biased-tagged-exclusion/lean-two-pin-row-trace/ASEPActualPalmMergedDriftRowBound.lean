import ASEPActualPalmFixedGradePairNormBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

theorem actualPalmMergedDriftDegreeNorm (ρ:ℝ) (v:Fin 2→ℝ) (n:ℕ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    ‖actualPalmMergedDriftCLM ρ v u‖≤(|ρ*v 0|+|ρ*v 1|)*√((n:ℝ)*(complexExchangeEnergy n u).toReal):=by
  rw [actualPalmMergedDriftCLM_apply]
  unfold actualPalmMergedOrdinaryDriftCloud
  rw [Fin.sum_univ_two]
  have h (j:Fin 2):‖actualPalmOrdinaryAxisSkewCloud j u‖≤2*√((n:ℝ)*(complexExchangeEnergy n u).toReal):=by
    unfold actualPalmOrdinaryAxisSkewCloud
    change ‖actualDiagonalTranslateLp (Pi.single j 1) u-actualDiagonalTranslateLp (-(Pi.single j 1)) u‖≤_
    rw [show actualDiagonalTranslateLp (Pi.single j 1) u-actualDiagonalTranslateLp (-(Pi.single j 1)) u=
      (actualDiagonalTranslateLp (Pi.single j 1) u-u)+(u-actualDiagonalTranslateLp (-(Pi.single j 1)) u) by abel]
    apply (norm_add_le _ _).trans
    rw [norm_sub_rev (actualDiagonalTranslateLp (Pi.single j 1) u) u]
    linarith [actualDiagonalTranslateDifferenceNorm n u hu (Pi.single j 1) ⟨j,Or.inl rfl⟩,
      actualDiagonalTranslateDifferenceNorm n u hu (-(Pi.single j 1)) ⟨j,Or.inr rfl⟩]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_div,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left (h 0) (show 0≤|ρ*v 0|/2 by positivity),
    mul_le_mul_of_nonneg_left (h 1) (show 0≤|ρ*v 1|/2 by positivity)]

theorem actualPalmMergedDriftHomogeneousTest (ρ:ℝ) (v:Fin 2→ℝ) (m n:ℕ) (hm:n≤m) (f g:GlobalCloudL2)
    (hf:actualDegreeAtMost m f) (hg:∀B,B.card≠n→g B=0):
    inner ℂ g (actualPalmMergedDriftCLM ρ v f)=inner ℂ g (actualPalmMergedDriftCLM ρ v (actualCloudDegreeLpRestriction f n)):=by
  conv_lhs => rw [←actualCloudDegreeLpFiniteSum m f hf]
  rw [map_sum,inner_sum]
  apply Finset.sum_eq_single n
  · intro k hk hkn
    rw [actualPalmMergedDriftCLM_apply]
    exact actualMergedDriftOffDiagonal k n ρ v _ _ (actualCloudDegreeLpHomogeneous _ _) hg hkn
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem actualGlobalReferenceEnergyHomogeneous (n:ℕ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    actualGlobalReferenceExchangeEnergy u=complexExchangeEnergy n u:=by
  rw [actualGlobalReferenceExchangeEnergyRaw]
  apply tsum_eq_single n
  intro m hmn
  rw [←actualCloudDegreeLpRestrictionEnergy u m,actualCloudDegreeRestrictionOtherZero n m u hu hmn]
  simp [complexExchangeEnergy]

#print axioms actualPalmMergedDriftDegreeNorm
#print axioms actualPalmMergedDriftHomogeneousTest
#print axioms actualGlobalReferenceEnergyHomogeneous
end
end ASEPTwoPin
