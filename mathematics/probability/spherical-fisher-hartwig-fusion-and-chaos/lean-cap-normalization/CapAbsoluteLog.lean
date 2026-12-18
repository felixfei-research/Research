import CapLogSeries
open Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def uncappedCharge (b : ℝ) (n : ℕ) : ℝ :=
  exp (-b*n) * ∏ j ∈ Finset.range n,
    (Gamma ((j:ℝ)+1-b) / Gamma ((j:ℝ)+1)) /
      (Gamma ((n:ℝ)+1-b) / Gamma ((n:ℝ)+1))

theorem sum_log_nat_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, log ((j:ℝ)+1) = log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul (by positivity) (by positivity), add_comm]

theorem log_uncappedCharge (b : ℝ) (hb : b < 1) (n : ℕ) (hn : 0 < n) :
    log (uncappedCharge b n) =
      (∑ j ∈ Finset.range n, gammaLogCorrection b ((j:ℝ)+1)) -
        n * gammaLogCorrection b ((n:ℝ)+1) + b*n*log (1+1/(n:ℝ)) -
        b/2*log (2*(n:ℝ)) - b*log (Stirling.stirlingSeq n) := by
  have hΓ (j : ℕ) : 0 < Gamma ((j:ℝ)+1-b) :=
    Gamma_pos_of_pos (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have hΓ' (j : ℕ) : 0 < Gamma ((j:ℝ)+1) := Gamma_pos_of_pos (by positivity)
  have hP : 0 < ∏ j ∈ Finset.range n,
      (Gamma ((j:ℝ)+1-b) / Gamma ((j:ℝ)+1)) /
      (Gamma ((n:ℝ)+1-b) / Gamma ((n:ℝ)+1)) :=
    Finset.prod_pos fun j _ => div_pos (div_pos (hΓ j) (hΓ' j)) (div_pos (hΓ n) (hΓ' n))
  unfold uncappedCharge
  rw [log_mul (exp_pos _).ne' hP.ne', log_exp, log_prod _ _ (fun j _ =>
    (div_pos (div_pos (hΓ j) (hΓ' j)) (div_pos (hΓ n) (hΓ' n))).ne')]
  have hpiece (j : ℕ) :
      log ((Gamma ((j:ℝ)+1-b) / Gamma ((j:ℝ)+1)) /
        (Gamma ((n:ℝ)+1-b) / Gamma ((n:ℝ)+1))) =
        (gammaLogCorrection b ((j:ℝ)+1) - b*log ((j:ℝ)+1)) -
        (gammaLogCorrection b ((n:ℝ)+1) - b*log ((n:ℝ)+1)) := by
    rw [log_div (div_pos (hΓ j) (hΓ' j)).ne' (div_pos (hΓ n) (hΓ' n)).ne',
      log_div (hΓ j).ne' (hΓ' j).ne', log_div (hΓ n).ne' (hΓ' n).ne']
    unfold gammaLogCorrection
    ring
  simp only [hpiece, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_log_nat_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog : 1+1/(n:ℝ) = ((n:ℝ)+1)/n := by field_simp
  rw [Stirling.log_stirlingSeq_formula, log_div hn'.ne' (exp_pos _).ne',
    log_exp, hlog, log_div (by positivity) hn'.ne']
  ring

def absoluteOneChargeConstant (b : ℝ) : ℝ :=
  exp ((∑' n : ℕ, gammaResidual b n) + (b*(b+1)/2)*eulerMascheroniConstant
    - b*(b+1)/2 + b - b/2*log 2 - b*log (sqrt π))

theorem uncappedCharge_absolute_limit (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    Tendsto (fun n : ℕ => uncappedCharge b n / (n:ℝ)^(b^2/2)) atTop
      (𝓝 (absoluteOneChargeConstant b)) := by
  let c := b*(b+1)/2
  have hS := (gammaResidual_summable b hb hb1).hasSum.tendsto_sum_nat
  have hH := tendsto_harmonic_sub_log.const_mul c
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq := (tendsto_const_nhds.add
    (tendsto_const_nhds.div_atTop hn : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 (1+0))).inv₀ (by norm_num)
  simp only [add_zero, inv_one] at hq
  have hcn : Tendsto (fun n : ℕ => (n:ℝ) * (c/((n:ℝ)+1))) atTop (𝓝 c) := by
    have h := hq.const_mul c
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hp' : 0 < 1+1/(n:ℝ) := by positivity
    field_simp [hn'.ne', hp.ne', hp'.ne']
  have hf : Tendsto (fun n : ℕ => (n:ℝ)*gammaLogCorrection b ((n:ℝ)+1)) atTop (𝓝 c) := by
    have hh := (gammaResidual_scaled_zero b hb hb1).add hcn
    simp only [zero_add] at hh
    apply hh.congr
    intro n
    unfold gammaResidual
    ring
  have hL : Tendsto (fun n : ℕ => (b*n)*log (1+1/(n:ℝ))) atTop (𝓝 b) := by
    have hh := (Real.tendsto_one_add_div_pow_exp 1).log (exp_pos 1).ne'
    rw [log_exp] at hh
    have hh' := hh.const_mul b
    simp only [mul_one] at hh'
    apply hh'.congr
    intro n
    rw [Real.log_pow]
    ring
  have hSt := (Stirling.tendsto_stirlingSeq_sqrt_pi.log
    (sqrt_pos_of_pos pi_pos).ne').const_mul b
  have h := (((hS.add hH).sub hf).add hL).sub
    (tendsto_const_nhds (x := b/2*log 2)) |>.sub hSt
  apply (Real.continuous_exp.continuousAt.tendsto.comp h).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hg (j : ℕ) : 0 < Gamma ((j:ℝ)+1-b) := Gamma_pos_of_pos
    (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have hg' (j : ℕ) : 0 < Gamma ((j:ℝ)+1) := Gamma_pos_of_pos (by positivity)
  have hp : 0 < uncappedCharge b n := by
    unfold uncappedCharge
    exact mul_pos (exp_pos _) (Finset.prod_pos fun i _ =>
      div_pos (div_pos (hg i) (hg' i)) (div_pos (hg n) (hg' n)))
  have he := log_uncappedCharge b hb1 n hn0
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hn'.ne'] at he
  have hSum : (∑ j ∈ Finset.range n, gammaResidual b j) =
      (∑ j ∈ Finset.range n, gammaLogCorrection b ((j:ℝ)+1)) - c*(harmonic n : ℝ) := by
    simp only [gammaResidual, Finset.sum_sub_distrib, harmonic, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_succ, div_eq_mul_inv, Finset.mul_sum, c]
    push_cast
    rfl
  dsimp only [Function.comp_apply]
  simp only [hSum]
  rw [← exp_log hp, ← exp_log (Real.rpow_pos_of_pos hn' (b^2/2)), ← exp_sub,
    log_rpow hn', he]
  congr 1
  dsimp [c]
  ring

#print axioms log_uncappedCharge
#print axioms uncappedCharge_absolute_limit
end SphericalCap
