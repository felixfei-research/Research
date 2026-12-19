import AABPoissonStripPGF
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000

theorem summable_mul_unit_powers (a : ℕ→ℝ) (ha : Summable (fun k => ‖a k‖)) (t : ℝ)
    (h0 : 0≤t) (h1 : t≤1) : Summable (fun k => a k*t^k) :=
  ha.of_norm_bounded (fun k => by
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg h0 _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 h1))

theorem real_pgf_zero_leading (a : ℕ→ℝ) (ha : Summable (fun k => ‖a k‖))
    (h : ∀ t : ℝ, 0<t → t≤1 → (∑' k, a k*t^k)=0) : a 0=0 := by
  let B := ∑' k : ℕ,‖a (k+1)‖
  have hB : 0≤B := tsum_nonneg (fun _ => norm_nonneg _)
  have hs : Summable (fun k : ℕ => ‖a (k+1)‖) := (summable_nat_add_iff 1).mpr ha
  have he (t : ℝ) (ht0 : 0<t) (ht1 : t≤1) : a 0 + t*(∑' k : ℕ, a (k+1)*t^k)=0 := by
    have ht := summable_mul_unit_powers a ha t ht0.le ht1
    have H := ht.sum_add_tsum_nat_add 1
    rw [h t ht0 ht1] at H
    simp only [Finset.sum_range_one,pow_zero,mul_one] at H
    rw [← tsum_mul_left]
    have hf : (fun k : ℕ => t*(a (k+1)*t^k)) = (fun k : ℕ => a (k+1)*t^(k+1)) := by
      funext k
      rw [pow_succ]
      ring
    rw [hf]
    exact H
  have hb (t : ℝ) (ht0 : 0<t) (ht1 : t≤1) : ‖a 0‖≤t*B := by
    have hsp := summable_mul_unit_powers (fun k => a (k+1)) hs t ht0.le ht1
    have hb' (k : ℕ) : ‖a (k+1)*t^k‖≤‖a (k+1)‖ := by
      rw [norm_mul,Real.norm_of_nonneg (pow_nonneg ht0.le _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
    have hnorm := norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun k => norm_nonneg _) hb')
    have ht : ‖∑' k : ℕ, a (k+1)*t^k‖≤B := hnorm.trans
      (Summable.tsum_le_tsum hb' (hs.of_nonneg_of_le (fun k => norm_nonneg _) hb') hs)
    have hA : a 0=-(t*(∑' k : ℕ,a (k+1)*t^k)) := by linarith only [he t ht0 ht1]
    rw [hA,norm_neg,norm_mul,Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left ht ht0.le
  by_contra hz
  have hA : 0<‖a 0‖ := norm_pos_iff.mpr hz
  let t := min 1 (‖a 0‖/(2*(B+1)))
  have hden : 0<2*(B+1) := by positivity
  have ht0 : 0<t := lt_min (by norm_num) (div_pos hA hden)
  have ht1 : t≤1 := min_le_left _ _
  have hte : t*B≤(‖a 0‖/(2*(B+1)))*B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB
  have hsmall : (‖a 0‖/(2*(B+1)))*B<‖a 0‖ := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [hA,mul_nonneg hB hA.le]
  exact (not_lt_of_ge (hb t ht0 ht1)) (hte.trans_lt hsmall)

theorem real_pgf_all_coefficients_zero (a : ℕ→ℝ) (ha : Summable (fun k => ‖a k‖))
    (h : ∀ t : ℝ, 0<t → t≤1 → (∑' k,a k*t^k)=0) : ∀ k,a k=0 := by
  have step (a : ℕ→ℝ) (ha : Summable (fun k => ‖a k‖))
      (h : ∀ t : ℝ, 0<t → t≤1 → (∑' k,a k*t^k)=0) :
      ∀ t : ℝ, 0<t → t≤1 → (∑' k,a (k+1)*t^k)=0 := by
    intro t ht0 ht1
    have H := (summable_mul_unit_powers a ha t ht0.le ht1).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one,pow_zero,mul_one] at H
    rw [h t ht0 ht1,real_pgf_zero_leading a ha h,zero_add] at H
    simp_rw [pow_succ] at H
    have he : (fun k : ℕ => a (k+1)*(t^k*t)) = fun k => (a (k+1)*t^k)*t := by
      funext k
      ring
    rw [he,tsum_mul_right] at H
    exact (mul_eq_zero.mp H).resolve_right ht0.ne'
  intro k
  induction k generalizing a with
  | zero => exact real_pgf_zero_leading a ha h
  | succ k ih => exact ih (fun j => a (j+1)) ((summable_nat_add_iff 1).mpr ha) (step a ha h)

#print axioms real_pgf_all_coefficients_zero
end AABFluid
