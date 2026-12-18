import CaflischGridSines
open Finset
open scoped BigOperators
namespace CaflischStokes

theorem coord_absolute_le_length {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |(k i:ℝ)| ≤ length k := by
  unfold length sqNorm
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun j => (k j:ℝ)^2) (fun j _ => sq_nonneg _) (mem_univ i)

theorem integer_small_not_dvd {m : ℕ} {x : ℤ} (hm : 0 < m) (hx : x ≠ 0)
    (hsmall : |(x:ℝ)| < m) : ¬ (m:ℤ) ∣ x := by
  rintro ⟨q,rfl⟩
  have hq : q ≠ 0 := fun h => hx (by simp [h])
  have hq' : (1:ℤ) ≤ |q| := by have := abs_pos.mpr hq; omega
  have hqR : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast hq'
  push_cast at hsmall
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ))] at hsmall
  nlinarith [mul_le_mul_of_nonneg_left hqR (show 0 ≤ (m:ℝ) by positivity)]

theorem small_frequency_separation {d m : ℕ} (hm : 0 < m)
    (k l : Fin d → ℤ) (hkl : length k + length l < m) (hne : k ≠ l)
    (hopp : k ≠ fun i => -l i) :
    (∃ i, ¬ (m:ℤ) ∣ k i-l i) ∧ (∃ i, ¬ (m:ℤ) ∣ k i+l i) := by
  constructor
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! h; exact hne (funext h)
    refine ⟨i,integer_small_not_dvd hm (sub_ne_zero.mpr hi) ?_⟩
    push_cast
    exact (abs_sub _ _).trans_lt ((add_le_add (coord_absolute_le_length k i)
      (coord_absolute_le_length l i)).trans_lt hkl)
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ -l i := by
      by_contra! h; exact hopp (funext h)
    refine ⟨i,integer_small_not_dvd hm (by omega) ?_⟩
    push_cast
    exact (abs_add_le _ _).trans_lt ((add_le_add (coord_absolute_le_length k i)
      (coord_absolute_le_length l i)).trans_lt hkl)

theorem normsq_no_alias {d m : ℕ} (hm : 0 < m) (k : Fin d → ℤ) (φ : ℝ)
    (h : 2*length k < m) (hn : ∃ i, k i ≠ 0) :
    ∑ x : Fin d → Fin m, (sineProbe φ k x)^2 = (m:ℝ)^d/2 := by
  apply sine_probe_normsq hm
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,integer_small_not_dvd hm (by omega) ?_⟩
  push_cast
  rw [← two_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact (mul_le_mul_of_nonneg_left (coord_absolute_le_length k i) (by norm_num)).trans_lt h

theorem dyadic_count_log_length {L c : ℝ} (hL : 1 ≤ L) (hc : 0 < c)
    (hLarge : (36/c)^4 ≤ L) :
    ∃ m : ℕ, 0 < m ∧ Real.log L ≤ (12*Real.log 2)*m ∧
      ∀ l : Fin m, (36:ℝ)*(2:ℝ)^(l:ℕ) ≤ c*Real.sqrt L := by
  let S := Real.sqrt (Real.sqrt L)
  let M := ⌊S⌋₊
  let m := (Nat.log 2 M).succ
  have hL₀ : 0 ≤ L := by linarith
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hS : 1 ≤ S := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hL
  have hM : 0 < M := Nat.floor_pos.mpr hS
  have hMs : (M:ℝ) ≤ S := Nat.floor_le hS₀
  have hbound : (36/c) ≤ S := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    convert hLarge using 1 <;> ring
  have hS2 : S^2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hS4 : S^4 = L := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hS2,Real.sq_sqrt hL₀]
  have hScaled : (36:ℝ)*S ≤ c*Real.sqrt L := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hbound) hS₀
    rw [← hS2]
    nlinarith only [hh]
  refine ⟨m,Nat.succ_pos _,?_ ,?_⟩
  · have hsM : S < (M:ℝ)+1 := Nat.lt_floor_add_one S
    have hpow : (M:ℝ) < (2:ℝ)^m := by exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) M
    have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
    have hs' : S ≤ 2*(2:ℝ)^m := by nlinarith
    have hsLog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hS) hs'
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hsLog
    rw [← hS4,Real.log_pow]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.succ_pos (Nat.log 2 M)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hm hlog]
  · intro l
    have hl : (l:ℕ) ≤ Nat.log 2 M := Nat.le_of_lt_succ l.isLt
    have hpow : (2:ℝ)^(Nat.log 2 M) ≤ M := by
      exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
    have hp := (pow_right_mono₀ (show (1:ℝ) ≤ 2 by norm_num) hl).trans (hpow.trans hMs)
    exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans hScaled
end CaflischStokes
