import TaggedJumpTaylor
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Set Filter Finset
open scoped Topology BigOperators
namespace TaggedAlphaTwo

noncomputable def oneSidedExponent (θ A : ℝ) : ℂ := ∑' n, oneSidedJumpTerm θ A n

theorem tail_inverse_square (N : ℕ) (hN : 0<N) :
    (∑' n : ℕ, 1/((n+N:ℕ)+1:ℝ)^2)≤ 1/(N:ℝ) := by
  have H (n : ℕ) : 1/((n+N:ℕ)+1:ℝ)^2≤ 1/(n+N:ℕ) - 1/((n+N:ℕ)+1:ℝ) := by
    have hp : 0<((n+N:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n+N)
    have hp' : 0<((n+N:ℕ):ℝ)+1 := by positivity
    field_simp [hp.ne',hp'.ne']
    nlinarith only [hp]
  have hsum (m : ℕ) : (∑ n ∈ Finset.range m, (1/(n+N:ℕ) - 1/((n+N:ℕ)+1:ℝ))) =
      1/(N:ℝ)-1/(m+N:ℕ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      push_cast
      ring
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro m
  exact (Finset.sum_le_sum fun n _ => H n).trans_eq (hsum m) |>.trans (by
    exact sub_le_self _ (by positivity))

theorem tail_jump_series (θ A : ℝ) (hA : 0<A) (N : ℕ)
    (hN : A≤(N:ℝ)+1) : Summable (fun n => ‖oneSidedJumpTerm θ A (n+N)‖) := by
  have hp : Summable (fun n : ℕ => 1/((n+N:ℕ)+1:ℝ)^2) := by
    simpa [Nat.cast_add,add_assoc] using (summable_nat_add_iff (N+1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have hdom := hp.mul_left ((2+|θ|)/A)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  have ha : A≤((n+N:ℕ):ℝ)+1 := by push_cast; have := Nat.cast_nonneg (α:=ℝ) n; linarith
  simpa only [div_eq_mul_inv,one_mul,one_div] using term_tail_bound θ A (n+N) hA ha

theorem one_sided_tsum_error (θ A : ℝ) (hA : 2≤A) :
    ‖oneSidedExponent θ A -
      quadraticRate θ A * (harmonic ⌊A⌋₊ : ℂ)‖ ≤
      (|θ|^3*Real.exp |θ|+2*(2+|θ|))/A^2 := by
  let N := ⌊A⌋₊
  have hA0 : 0<A := by linarith
  have hNlo : (N:ℝ)≤A := Nat.floor_le hA0.le
  have hNhi : A<(N:ℝ)+1 := Nat.lt_floor_add_one A
  have hNhalf : A/2≤(N:ℝ) := by linarith
  have hNp : 0<N := by exact_mod_cast (show (0:ℝ)<N by linarith)
  have hTailNorm := tail_jump_series θ A hA0 N hNhi.le
  have hTail : Summable (fun n => oneSidedJumpTerm θ A (n+N)) := hTailNorm.of_norm
  have hAll := (summable_nat_add_iff N).mp hTail
  have hSum : ∑ n ∈ Finset.range N, quadraticRate θ A / ((n+1:ℝ):ℂ) =
      quadraticRate θ A * (harmonic N:ℂ) := by
    simp only [div_eq_mul_inv,← Finset.mul_sum]
    congr 1
    unfold harmonic
    push_cast
    simp [Nat.cast_add, Nat.cast_one]
  have hFin : ‖∑ n ∈ Finset.range N, oneSidedJumpTerm θ A n - quadraticRate θ A*(harmonic N:ℂ)‖
      ≤ A*(|θ|^3*Real.exp |θ|/A^3) := by
    rw [←hSum,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Finset.range N, (|θ|^3*Real.exp |θ|/A^3) := by
        apply Finset.sum_le_sum
        intro n hn
        have hh : (n:ℝ)+1≤(N:ℝ) := by
          exact_mod_cast (show n+1≤N from Nat.succ_le_of_lt (Finset.mem_range.mp hn))
        exact term_error_small θ A n hA0 (hh.trans hNlo)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hNlo (by positivity)
  have hTailB : ‖∑' n,oneSidedJumpTerm θ A (n+N)‖ ≤ (2+|θ|)/A*(2/A) := by
    refine (norm_tsum_le_tsum_norm hTailNorm).trans ?_
    have hp : Summable (fun n : ℕ => 1/((n+N:ℕ)+1:ℝ)^2) := by
      simpa [Nat.cast_add,add_assoc] using (summable_nat_add_iff (N+1)).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
    have hh := hTailNorm.tsum_le_tsum (g:=fun n => ((2+|θ|)/A)*(1/((n+N:ℕ)+1:ℝ)^2)) (fun n => by
      have hn : A≤((n+N:ℕ):ℝ)+1 := by push_cast; have := Nat.cast_nonneg (α:=ℝ) n; linarith
      exact (term_tail_bound θ A (n+N) hA0 hn).trans_eq (by ring))
      (hp.mul_left _)
    rw [tsum_mul_left] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ((tail_inverse_square N hNp).trans ?_) (by positivity))
    have hn0 : 0<(N:ℝ) := by exact_mod_cast hNp
    exact (div_le_div_iff₀ hn0 hA0).mpr (by linarith)
  unfold oneSidedExponent
  rw [←hAll.sum_add_tsum_nat_add N]
  rw [add_sub_right_comm]
  exact ((norm_add_le _ _).trans (add_le_add hFin hTailB)).trans_eq (by
    field_simp [hA0.ne'] <;> ring)

end TaggedAlphaTwo
