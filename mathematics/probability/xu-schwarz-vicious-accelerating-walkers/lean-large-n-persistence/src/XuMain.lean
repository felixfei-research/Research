import XuLowerRate
open MeasureTheory Set
namespace XuLargeN

theorem mesh_threshold_exists :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4096 ≤ n ∧ lowerGrid n ≤ 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (4096:ℝ) (meshConstant^2))
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · have h : (4096:ℝ) ≤ n := ((le_max_left _ _).trans hN.le).trans (by exact_mod_cast hn)
    exact_mod_cast h
  · have hm : meshConstant^2 ≤ (n:ℝ) :=
      ((le_max_right _ _).trans hN.le).trans (by exact_mod_cast hn)
    have ht : meshConstant ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq meshConstant_pos.le]
      exact Real.sqrt_le_sqrt hm
    have hs := meshConstant_pos.trans_le ht
    exact (div_le_one hs).2 ht

theorem scale_constants_positive {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) :
    0 < 1/(1536*meshConstant) ∧ 0 < 9/8-2*Real.log p := by
  refine ⟨by have := meshConstant_pos; positivity, ?_⟩
  linarith [Real.log_nonpos hp.1.le hp.2]

#print axioms mesh_threshold_exists
#print axioms scale_constants_positive
#print axioms physical_theta_upper
#print axioms physical_theta_lower
end XuLargeN
