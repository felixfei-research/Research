import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

open scoped InnerProductSpace

namespace RestrictedLandauSector

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact occupied-sector extraction used in the microscopic CDZ counterexample.
The inputs are the three spectral moment bounds for the actual trial vector. -/
theorem occupied_bounded_momentum
    (k : ι → E) (e : E) (w energy : ι → ℝ) (A B S : ℝ)
    (he : ‖e‖ = 1) (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (hw : ∀ i, 0 ≤ w i) (hen : ∀ i, 0 ≤ energy i)
    (hws : Summable w) (hwn : (∑' i, w i) = 1)
    (hEs : Summable fun i ↦ w i * energy i)
    (hSs : Summable fun i ↦ w i * ‖k i‖^2)
    (hE : (∑' i, w i * energy i) ≤ A)
    (hM : B ≤ (∑' i, w i * ⟪k i,e⟫_ℝ))
    (hS' : (∑' i, w i * ‖k i‖^2) ≤ S) :
    ∃ i, 0 < w i ∧ B/8 ≤ ⟪k i,e⟫_ℝ ∧ ‖k i‖ ≤ 8*S/B ∧
      energy i ≤ (2*A/B)*⟪k i,e⟫_ℝ - A/2 := by
  classical
  let m (i : ι) := ⟪k i,e⟫_ℝ
  let s := 2*A/B
  let K := 8*S/B
  have hs : 0 < s := div_pos (by linarith) hB
  have hK : 0 < K := div_pos (by linarith) hB
  have hmabs (i : ι) : |m i| ≤ ‖k i‖ := by
    simpa only [he,mul_one] using abs_real_inner_le_norm (k i) e
  have hmle (i : ι) : m i ≤ ‖k i‖ := (le_abs_self _).trans (hmabs i)
  have hMs : Summable fun i ↦ w i * m i := by
    apply (hws.add hSs).of_norm_bounded
    intro i
    change ‖w i*m i‖ ≤ w i + w i*‖k i‖^2
    have hi : ‖k i‖ ≤ 1+‖k i‖^2 := by nlinarith [sq_nonneg (‖k i‖-(1:ℝ)/2)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i)]
    calc
      w i * |m i| ≤ w i * ‖k i‖ := mul_le_mul_of_nonneg_left (hmabs i) (hw i)
      _ ≤ w i * (1+‖k i‖^2) := mul_le_mul_of_nonneg_left hi (hw i)
      _ = _ := by ring
  have hsB : s*B = 2*A := by
    dsimp [s]
    field_simp [ne_of_gt hB] <;> ring
  have hsKS : (s/K)*S = A/4 := by
    dsimp [s,K]
    field_simp [ne_of_gt hB,ne_of_gt hS] <;> ring
  let G (i : ι) := w i*energy i - s*(w i*m i)
  let C (i : ι) := (-A/2)*w i - (s/K)*(w i*‖k i‖^2)
  have hG : Summable G := hEs.sub (hMs.mul_left s)
  have hC : Summable C := (hws.mul_left (-A/2)).sub (hSs.mul_left (s/K))
  by_contra hnone
  have hp : ∀ i, C i ≤ G i := by
    intro i
    by_cases hi : 0 < w i
    · have t0 : 0 ≤ (s/K)*‖k i‖^2 := mul_nonneg (div_nonneg hs.le hK.le) (sq_nonneg _)
      have ht : -A/2 - (s/K)*‖k i‖^2 ≤ energy i - s*m i := by
        by_cases hlow : m i < B/8
        · have hlow' := mul_le_mul_of_nonneg_left hlow.le hs.le
          have hscale : s*(B/8)=A/4 := by linarith only [hsB]
          linarith only [hlow',hscale,hen i,hA,t0]
        · by_cases hhigh : K < ‖k i‖
          · have hm2 : ‖k i‖ ≤ ‖k i‖^2/K := by
              apply (le_div_iff₀ hK).2
              nlinarith only [mul_le_mul_of_nonneg_right hhigh.le (norm_nonneg (k i))]
            have hbound : s*m i ≤ (s/K)*‖k i‖^2 := calc
              _ ≤ s*‖k i‖ := mul_le_mul_of_nonneg_left (hmle i) hs.le
              _ ≤ s*(‖k i‖^2/K) := mul_le_mul_of_nonneg_left hm2 hs.le
              _ = _ := by ring
            linarith only [hbound,hen i,hA,t0]
          · have hgi : ¬ energy i ≤ s*m i-A/2 := fun h ↦
              hnone ⟨i,hi,le_of_not_gt hlow,le_of_not_gt hhigh,h⟩
            linarith only [lt_of_not_ge hgi,t0]
      unfold C G
      convert mul_le_mul_of_nonneg_left ht (hw i) using 1 <;> ring
    · have hz : w i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
      simp [G,C,hz]
  have hCmp := Summable.tsum_le_tsum hp hC hG
  have hC_eq : (∑' i, C i) = -A/2-(s/K)*(∑' i, w i*‖k i‖^2) := by
    unfold C
    rw [(hws.mul_left (-A/2)).tsum_sub (hSs.mul_left (s/K)),tsum_mul_left,tsum_mul_left,hwn,mul_one]
  have hG_eq : (∑' i, G i) = (∑' i, w i*energy i)-s*(∑' i, w i*m i) := by
    unfold G
    rw [hEs.tsum_sub (hMs.mul_left s),tsum_mul_left]
  have hRhs : (∑' i, G i) ≤ -A := by
    rw [hG_eq]
    have hMm : B ≤ (∑' i, w i*m i) := hM
    have hh := mul_le_mul_of_nonneg_left hMm hs.le
    linarith only [hh,hsB,hE]
  have hLhs : -(3*A/4) ≤ (∑' i, C i) := by
    rw [hC_eq]
    have hh := mul_le_mul_of_nonneg_left hS' (div_nonneg hs.le hK.le)
    linarith only [hh,hsKS]
  linarith only [hCmp,hRhs,hLhs,hA]

/-- Same witness at every strictly larger cutoff, for the paper's actual
norm-denominator excitation edge. In particular the momentum is nonzero. -/
theorem occupied_sector_inside_cutoff
    (k : ι → E) (e : E) (w energy : ι → ℝ) (A B S cutoff : ℝ)
    (he : ‖e‖ = 1) (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (hw : ∀ i, 0 ≤ w i) (hen : ∀ i, 0 ≤ energy i)
    (hws : Summable w) (hwn : (∑' i, w i) = 1)
    (hEs : Summable fun i ↦ w i * energy i)
    (hSs : Summable fun i ↦ w i * ‖k i‖^2)
    (hE : (∑' i, w i * energy i) ≤ A)
    (hM : B ≤ (∑' i, w i * ⟪k i,e⟫_ℝ))
    (hS' : (∑' i, w i * ‖k i‖^2) ≤ S)
    (hcut : 8*S/B < cutoff) :
    ∃ i, 0 < w i ∧ 0 < ‖k i‖ ∧ ‖k i‖ < cutoff ∧
      energy i / ‖k i‖ ≤ 2*A/B := by
  obtain ⟨i,hi,hm,hk,hEk⟩ :=
    occupied_bounded_momentum k e w energy A B S he hA hB hS hw hen hws hwn hEs hSs hE hM hS'
  have hmoment : ⟪k i,e⟫_ℝ ≤ ‖k i‖ := by
    simpa only [he,mul_one] using real_inner_le_norm (k i) e
  have hki : 0 < ‖k i‖ := ((div_pos hB (by norm_num : (0:ℝ)<8)).trans_le hm).trans_le hmoment
  refine ⟨i,hi,hki,hk.trans_lt hcut,(div_le_iff₀ hki).2 ?_⟩
  have hs : 0 ≤ 2*A/B := div_nonneg (by linarith) hB.le
  linarith only [hEk, mul_le_mul_of_nonneg_left hmoment hs,hA]

end RestrictedLandauSector

#print axioms RestrictedLandauSector.occupied_bounded_momentum
#print axioms RestrictedLandauSector.occupied_sector_inside_cutoff
