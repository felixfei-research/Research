import ASEPActualPalmBallisticCommonPinTestPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem ballisticFinitePairCauchy (D:Finset ℕ) (K:ℝ≥0∞) (hK:K≠⊤)
    (M Z:ℕ→ℝ≥0∞) (P:ℕ→ℝ) (hM:∀k∈D,M k≠⊤) (hZ:∀k∈D,Z k≠⊤)
    (hP:∀k∈D,0≤P k) (h:∀k∈D,ENNReal.ofReal ((P k)^2)≤K*M k*Z k):
    ENNReal.ofReal ((∑k∈D,P k)^2)≤K*(∑k∈D,M k)*(∑k∈D,Z k):=by
  have hp (k:ℕ) (hk:k∈D):P k≤Real.sqrt (K.toReal*(M k).toReal)*Real.sqrt (Z k).toReal:=by
    have hr:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (hM k hk)) (hZ k hk)) (h k hk)
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul] at hr
    apply (sq_le_sq₀ (hP k hk) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hr
  have hsum:∑k∈D,P k≤∑k∈D,Real.sqrt (K.toReal*(M k).toReal)*Real.sqrt (Z k).toReal:=Finset.sum_le_sum hp
  have hs0:0≤∑k∈D,P k:=Finset.sum_nonneg hP
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq D (fun k=>Real.sqrt (K.toReal*(M k).toReal)) (fun k=>Real.sqrt (Z k).toReal)
  have hsq:(∑k∈D,P k)^2≤K.toReal*(∑k∈D,(M k).toReal)*(∑k∈D,(Z k).toReal):=by
    apply ((sq_le_sq₀ hs0 (hs0.trans hsum)).mpr hsum).trans
    simp_rw [Real.sq_sqrt (by positivity:0≤K.toReal*(M _).toReal),Real.sq_sqrt ENNReal.toReal_nonneg] at hcs
    rw [←Finset.mul_sum] at hcs
    exact hcs
  apply (ENNReal.ofReal_le_ofReal hsq).trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hK]
  have hms:ENNReal.ofReal (∑n∈D,(M n).toReal)=∑n∈D,M n:=by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _=>ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun n hn=>ENNReal.ofReal_toReal (hM n hn)
  have hzs:ENNReal.ofReal (∑n∈D,(Z n).toReal)=∑n∈D,Z n:=by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _=>ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun n hn=>ENNReal.ofReal_toReal (hZ n hn)
  rw [hms,hzs]

#print axioms ballisticFinitePairCauchy
end
end ASEPTwoPin
