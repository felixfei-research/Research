import ASEPGenericDyadicPolygon
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepDyadicHatUnique (t:ℝ)(n j k:ℕ)
    (hj:asepDyadicHat ((2:ℝ)^n*t-j)≠0) (hk:asepDyadicHat ((2:ℝ)^n*t-k)≠0):j=k:=by
  have h1:0<(2:ℝ)^n*t-(j:ℝ)∧(2:ℝ)^n*t-(j:ℝ)<1:=of_not_not fun H=>hj (asepDyadicHatSupport _ H)
  have h2:0<(2:ℝ)^n*t-(k:ℝ)∧(2:ℝ)^n*t-(k:ℝ)<1:=of_not_not fun H=>hk (asepDyadicHatSupport _ H)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hh:(j:ℝ)+1≤k:=by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [h1.2,h2.1]
  · have hh:(k:ℝ)+1≤j:=by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [h2.2,h1.1]
theorem asepDyadicPolygonUniformDifference (z:ℕ→ℝ)(n:ℕ)(A:ℝ)(hA:0≤A)
    (hZ:∀k<2^n,|z (2^n+k)|≤A) (t:ℝ):
    |asepDyadicPolygon z (n+1) t-asepDyadicPolygon z n t|≤asepDyadicScale n/2*A:=by
  rw [asepDyadicPolygonRefinement,abs_mul,abs_of_nonneg (by unfold asepDyadicScale;positivity)]
  apply mul_le_mul_of_nonneg_left _ (by unfold asepDyadicScale;positivity)
  by_cases h:∃k:ℕ,k<2^n∧asepDyadicHat ((2:ℝ)^n*t-k)≠0
  · obtain ⟨k,hk,hkn⟩:=h
    rw [Finset.sum_eq_single k]
    · rw [abs_mul,abs_of_nonneg (asepDyadicHatBound _).1]
      exact (mul_le_mul_of_nonneg_right (hZ k hk) (asepDyadicHatBound _).1).trans (by nlinarith [(asepDyadicHatBound ((2:ℝ)^n*t-k)).2])
    · intro j hj hjk
      have H:asepDyadicHat ((2:ℝ)^n*t-j)=0:=by
        by_contra hne
        exact hjk (asepDyadicHatUnique t n j k hne hkn)
      rw [H,mul_zero]
    · exact fun h=>False.elim (h (Finset.mem_range.mpr hk))
  · push_neg at h
    have H:(∑k∈Finset.range (2^n),z (2^n+k)*asepDyadicHat ((2:ℝ)^n*t-k))=0:=by
      apply Finset.sum_eq_zero
      intro j hj
      rw [h j (Finset.mem_range.mp hj),mul_zero]
    rw [H,abs_zero]
    exact hA
def asepDyadicPolygonMap (z:ℕ→ℝ)(n:ℕ):C(Set.Icc (0:ℝ) 1,ℝ):=
  ⟨fun t=>asepDyadicPolygon z n t.val,(asepDyadicPolygonContinuous z n).comp continuous_subtype_val⟩
theorem asepDyadicPolygonMapDifference (z:ℕ→ℝ)(n:ℕ)(A:ℝ)(hA:0≤A)
    (hZ:∀k<2^n,|z (2^n+k)|≤A):
    ‖asepDyadicPolygonMap z (n+1)-asepDyadicPolygonMap z n‖≤asepDyadicScale n/2*A:=by
  apply (ContinuousMap.norm_le (asepDyadicPolygonMap z (n+1)-asepDyadicPolygonMap z n) (by unfold asepDyadicScale;positivity)).mpr
  intro t
  exact asepDyadicPolygonUniformDifference z n A hA hZ t.val
#print axioms asepDyadicHatUnique
#print axioms asepDyadicPolygonUniformDifference
#print axioms asepDyadicPolygonMapDifference
end
end ASEPTwoPin
