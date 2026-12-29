import ASEPActualPalmFourierGapBallisticProjectedIdentity
import ASEPActualPalmStripCycleCutoffVanishing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmGlobalReferenceFiniteDegreeNorm (m:ℕ) (g:GlobalCloudL2) (hm:actualDegreeAtMost m g):
    actualGlobalReferenceExchangeEnergy g≤(32*m:ℕ)*ENNReal.ofReal (‖g‖^2):=by
  rw [actualGlobalReferenceExchangeEnergyRaw,←actualCloudDegreeMassSum,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn:n≤m
  · have h:=actualReferenceEnergy_le_mass n (g:Finset Site→ℂ)
    rw [←actualPalmReferenceEnergyDegreeRestriction n g] at h
    have he:homogeneousSqMass n (g:Finset Site→ℂ)=homogeneousSqMass n (actualCloudDegreeLpRestriction g n):=by
      unfold homogeneousSqMass
      apply tsum_congr;intro B
      split_ifs with hB
      · change ENNReal.ofReal (‖g B‖^2)=ENNReal.ofReal (‖actualCloudDegreeRestriction g n B‖^2)
        simp [actualCloudDegreeRestriction,hB]
      · rfl
    rw [he,actualPalmHomogeneousMassExact n _ (actualCloudDegreeLpHomogeneous g n)] at h
    have hn':(32*n:ℕ)≤(32*m:ℕ):=Nat.mul_le_mul_left _ hn
    have hcast:((32*n:ℕ):ℝ≥0∞)≤((32*m:ℕ):ℝ≥0∞):=by exact_mod_cast hn'
    exact (actualPalmReferenceEnergyDegreeRestriction n g ▸ h).trans (mul_le_mul_right' hcast _)
  · have hzero:homogeneousSqMass n (g:Finset Site→ℂ)=0:=by
      unfold homogeneousSqMass
      have h:∀B:Finset Site,(if B.card=n then ENNReal.ofReal (‖g B‖^2) else 0)=0:=by
        intro B;split_ifs with hB
        · rw [hm B (by omega),norm_zero];simp
        · rfl
      simp_rw [h,tsum_zero]
    have h:=actualReferenceEnergy_le_mass n (g:Finset Site→ℂ)
    rw [hzero,mul_zero] at h
    exact h.trans (zero_le _)

theorem actualPalmGlobalReferenceFiniteDegreeFinite (m:ℕ) (g:GlobalCloudL2) (hm:actualDegreeAtMost m g):
    actualGlobalReferenceExchangeEnergy g≠⊤:=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (actualPalmGlobalReferenceFiniteDegreeNorm m g hm)

theorem actualPalmFiniteDegreeStripPairNorm (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (m n:ℕ) (g u:GlobalCloudL2)
    (hg:actualDegreeAtMost m g) (hu:actualDegreeAtMost n u):
    ‖actualStripCyclePair ρ hρ hρ1 g u‖≤
      (324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
      Real.sqrt ((32*m:ℕ):ℝ)*Real.sqrt ((32*n:ℕ):ℝ)*‖g‖*‖u‖:=by
  have hG:=actualPalmGlobalReferenceFiniteDegreeFinite m g hg
  have hU:=actualPalmGlobalReferenceFiniteDegreeFinite n u hu
  have h1:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (actualPalmGlobalReferenceFiniteDegreeNorm m g hg)
  have h2:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (actualPalmGlobalReferenceFiniteDegreeNorm n u hu)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sq_nonneg _)] at h1 h2
  have hh:0≤324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4:=by positivity
  apply ((actualStripCyclePairSector ρ hρ hρ1 g u hG hU).2).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hh) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity)).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  ring

#print axioms actualPalmGlobalReferenceFiniteDegreeNorm
#print axioms actualPalmGlobalReferenceFiniteDegreeFinite
#print axioms actualPalmFiniteDegreeStripPairNorm
end
end ASEPTwoPin
