import RKUniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Constructions

namespace RKExactExtension
open Filter
open scoped Topology
noncomputable section

theorem geometric_nodes_cross_window
    {I : Type*} (c : I → ℝ) (m M q : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hqS : M*q ≤ m/4)
    (hcL : ∀ i, c i ≠ 0 → m ≤ |c i|)
    (hcU : ∀ i, |c i| ≤ M) :
    StrictAnti (fun k : ℕ => q^k) ∧ Tendsto (fun k : ℕ => q^k) atTop (𝓝 0) ∧
      ∀ j k : ℕ, j ≠ k → ∀ i s : I, c i ≠ 0 →
        (m/4)*q^j ≤ dist (c s*q^k) (c i*q^j) := by
  have hanti : StrictAnti (fun k : ℕ => q^k) :=
    pow_right_strictAnti₀ hq0 hq1
  have hfast (j k : ℕ) (hjk : j < k) : M*q^k ≤ (m/4)*q^j := by
    have he := hanti.antitone (show j+1 ≤ k by omega)
    calc
      _ ≤ M*q^(j+1) := mul_le_mul_of_nonneg_left he hM.le
      _ = (M*q)*q^j := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hqS (by positivity)
  refine ⟨hanti,tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1,?_⟩
  intro j k hjk i s hi
  rw [Real.dist_eq]
  have hpj : 0 ≤ q^j := by positivity
  have hpk : 0 ≤ q^k := by positivity
  rcases lt_or_gt_of_ne hjk with hj | hk
  · have hrev := abs_sub_abs_le_abs_sub (c i*q^j) (c s*q^k)
    rw [abs_mul,abs_mul,abs_of_nonneg hpj,abs_of_nonneg hpk,abs_sub_comm] at hrev
    nlinarith [hfast j k hj,
      mul_le_mul_of_nonneg_right (hcL i hi) hpj,
      mul_le_mul_of_nonneg_right (hcU s) hpk, mul_nonneg hm.le hpj]
  · by_cases hs : c s = 0
    · simp only [hs,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg hpj]
      exact mul_le_mul_of_nonneg_right (by linarith [hcL i hi]) hpj
    · have hrev := abs_sub_abs_le_abs_sub (c s*q^k) (c i*q^j)
      rw [abs_mul,abs_mul,abs_of_nonneg hpk,abs_of_nonneg hpj] at hrev
      have hp := hanti.antitone hk.le
      nlinarith [hfast k j hk,
        mul_le_mul_of_nonneg_right (hcL s hs) hpk,
        mul_le_mul_of_nonneg_right (hcU i) hpj, mul_nonneg hm.le hpk,
        mul_le_mul_of_nonneg_left hp hm.le]

end
end RKExactExtension
