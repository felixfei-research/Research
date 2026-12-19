import XuGaussianCovariance
import Mathlib.Algebra.Order.Ring.GeomSum
open Set
open scoped BigOperators
namespace XuLargeN

theorem exp_geom_sum_le (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, q^j) ≤ (1-q)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  have h := geom_sum_mul q m
  calc
    _ = -((∑ j ∈ Finset.range m, q^j)*(q-1)) := by ring
    _ = 1-q^m := by rw [h]; ring
    _ ≤ _ := sub_le_self _ (pow_nonneg hq₀ _)

theorem geometric_distance_row (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1) {m i : ℕ} (hi : i < m) :
    (∑ j ∈ Finset.range m, q^(if i ≤ j then j-i else i-j)) ≤ 2*(1-q)⁻¹ := by
  classical
  let A := (Finset.range m).filter (i ≤ ·)
  let B := (Finset.range m).filter (fun j => ¬ i ≤ j)
  have hA : (∑ j ∈ A, q^(j-i)) ≤ ∑ j ∈ Finset.range m, q^j := by
    rw [← Finset.sum_image (s := A) (g := fun j => j-i) (f := fun j => q^j)
      (fun j hj k hk h => by
        have hji := (Finset.mem_filter.mp hj).2
        have hki := (Finset.mem_filter.mp hk).2
        dsimp at h
        omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have hkm := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    · intros; positivity
  have hB : (∑ j ∈ B, q^(i-j)) ≤ ∑ j ∈ Finset.range m, q^j := by
    rw [← Finset.sum_image (s := B) (g := fun j => i-j) (f := fun j => q^j)
      (fun j hj k hk h => by
        have hji := (Finset.mem_filter.mp hj).2
        have hki := (Finset.mem_filter.mp hk).2
        dsimp at h
        omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intros; positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (i ≤ ·)]
  have h₁ : ∑ j ∈ A, q^(if i ≤ j then j-i else i-j) = ∑ j ∈ A, q^(j-i) :=
    Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
  have h₂ : ∑ j ∈ B, q^(if i ≤ j then j-i else i-j) = ∑ j ∈ B, q^(i-j) :=
    Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
  change (∑ j ∈ A, q^(if i ≤ j then j-i else i-j)) +
      (∑ j ∈ B, q^(if i ≤ j then j-i else i-j)) ≤ _
  rw [h₁,h₂]
  linarith [exp_geom_sum_le q hq₀ hq m]

theorem geometric_covariance_row {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) {m i : ℕ} (hi : i < m) :
    (∑ j ∈ Finset.range m, |sampledCovariance (i*δ) (j*δ)|) ≤ 6/δ := by
  let q := Real.exp (-δ/2)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [hd.1])
  have hgeom := geometric_distance_row q hq₀.le hq hi
  have hp (j : ℕ) :
      |sampledCovariance (i*δ) (j*δ)| ≤ q^(if i ≤ j then j-i else i-j) := by
    have h := sampledCovariance_abs_bound (s := (i:ℝ)*δ) (t := (j:ℝ)*δ)
      (mul_nonneg (Nat.cast_nonneg _) hd.1.le) (mul_nonneg (Nat.cast_nonneg _) hd.1.le)
    apply h.trans_eq
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    rw [← sub_mul,abs_mul,abs_of_pos hd.1]
    split_ifs with hji
    · rw [Nat.cast_sub hji, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
      ring
    · have hij : j ≤ i := by omega
      rw [Nat.cast_sub hij, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
      ring
  apply (Finset.sum_le_sum (fun j _ => hp j)).trans (hgeom.trans ?_)
  have hh := Real.add_one_le_exp (δ/2)
  have hr : q*(1+δ/2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hh hq₀.le
    have he : q*Real.exp (δ/2) = 1 := by unfold q; rw [← Real.exp_add]; convert Real.exp_zero using 1; ring
    rw [he] at h
    linarith
  have hden : δ ≤ 3*(1-q) := by nlinarith [hd.2,mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hq.le)]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (sub_pos.mpr hq) hd.1).mpr
  linarith

end XuLargeN
