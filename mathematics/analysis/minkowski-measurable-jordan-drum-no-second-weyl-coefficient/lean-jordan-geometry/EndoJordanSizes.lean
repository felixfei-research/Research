import EndoJordanWindows
import Mathlib.Analysis.PSeries
noncomputable section
namespace EndoJordan
open Set Filter
open scoped BigOperators Topology

theorem radius_antitone {D : ℝ} (hD : 0<D) (q : ℕ) : Antitone (radius D q) := by
  intro n m hn
  unfold radius
  exact Real.rpow_le_rpow_of_nonpos (by
      exact_mod_cast (Nat.succ_pos n).trans_le (EndoSpray.blockEdge_self_le _ _))
    (by exact_mod_cast (EndoSpray.blockEdge_mono _ (Nat.succ_le_succ hn))) (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ)≤0) hD.le)

theorem exponent_decay {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) : (q:ℝ)-((2*q+1:ℕ):ℝ)/D < -1 := by
  have hDp : 0<D := by linarith
  have hh := (div_lt_iff₀ (sub_pos.mpr hD₂)).mp hq
  push_cast
  have H : (q:ℝ)+1 < ((2:ℝ)*q+1)/D := by
    apply (lt_div_iff₀ hDp).2
    nlinarith
  linarith

theorem row_radius_summable {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) : Summable fun n => (rows q n:ℝ)*radius D q n := by
  let u : ℝ := ((2*q+1:ℕ):ℝ)
  let a : ℝ := (q:ℝ)-u/D
  let C : ℝ := (1/u)^(-1/D)
  have hDp : 0<D := by linarith
  have hu : 0<u := by unfold u; positivity
  have hp : a < -1 := exponent_decay hD hD₂ q hq
  have hS : Summable fun n : ℕ => ((n+1:ℕ):ℝ)^a := by
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  apply (hS.mul_left C).of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (radius_pos _ _ _).le)
  intro n
  let s : ℝ := ((n+1:ℕ):ℝ)
  have hs : 0<s := by unfold s; positivity
  have hL : s^u * (1/u) ≤ (EndoSpray.blockEdge (2*q) (n+1):ℝ) := by
    have hh := EndoSpray.blockEdge_lower (2*q) (n+1)
    unfold u s
    rw [Real.rpow_natCast,div_eq_mul_one_div] at *
    simpa only [one_mul] using hh
  unfold rows radius
  rw [Nat.cast_pow]
  have H := Real.rpow_le_rpow_of_nonpos (show 0<s^u*(1/u) by positivity) hL (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ)≤0) hDp.le)
  calc
    _ ≤ s^q*(s^u*(1/u))^(-1/D) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = C*s^a := by
      rw [Real.mul_rpow (by positivity : 0≤s^u) (by positivity : 0≤1/u),
        ← Real.rpow_mul hs.le,← Real.rpow_natCast, show u*(-1/D)= -u/D by ring,
        ← mul_assoc,← Real.rpow_add hs, mul_comm]
      simp [C,a,sub_eq_add_neg,neg_div]

theorem origin_bound_summable {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) : Summable fun n => boxX D q n+interGap D q n := by
  have hS := row_radius_summable hD hD₂ q hq
  apply (hS.mul_left 6).of_nonneg_of_le
  · intro n
    have hi : (1:ℝ)≤(rows q n:ℝ) := by
      exact_mod_cast (one_le_pow₀ (by omega : 1≤n+1) : 1≤(n+1)^q)
    have H : 0 ≤ 2*(rows q n:ℝ)-1 := by linarith
    unfold boxX interGap
    exact add_nonneg (add_nonneg (by
      exact mul_nonneg (by positivity) (radius_pos _ _ _).le)
      (mul_nonneg H (gap_pos _ _ _).le))
      (mul_nonneg (radius_pos _ _ _).le (Real.exp_pos _).le)
  · intro n
    have hi : (1:ℝ)≤(rows q n:ℝ) := by
      exact_mod_cast (one_le_pow₀ (by omega : 1≤n+1) : 1≤(n+1)^q)
    have h' : 0 ≤ 2*(rows q n:ℝ)-1 := by linarith
    have hG := mul_le_mul_of_nonneg_left (gap_lt_radius D q n).le h'
    have hN := radius_antitone (show 0<D by linarith) q (Nat.le_succ n)
    have hiG : interGap D q n≤radius D q n := by
      unfold interGap
      have hx : Real.exp (-((n+1:ℕ):ℝ)^2)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      exact ((mul_le_mul_of_nonneg_left hx (radius_pos D q (n+1)).le).trans_eq (mul_one _)).trans hN
    have hp := radius_pos D q n
    have hj := mul_le_mul_of_nonneg_right hi hp.le
    unfold boxX
    simp only [one_mul] at hj
    linarith
theorem printed_origin_tendsto {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) :
    Tendsto (originX D q) atTop (𝓝 (∑' n, (boxX D q n+interGap D q n))) :=
  (origin_bound_summable hD hD₂ q hq).tendsto_sum_tsum_nat

#print axioms printed_origin_tendsto
end EndoJordan
