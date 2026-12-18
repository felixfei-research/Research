import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace AABRepair

/-- Backward recurrence requires no conditioning on future good events. -/
theorem residual_bound (R : ℕ → ℝ) {q E : ℝ}
    (hq : 0≤q) (hq1 : q<1) (hE : 0≤E)
    (hr : ∀ j, R (j+1) ≤ q * R j + E) (j : ℕ) :
    R j ≤ q^j * R 0 + E/(1-q) := by
  have hp : 0<1-q := by linarith
  induction j with
  | zero => simp [div_nonneg hE hp.le]
  | succ j ih =>
    calc
      _ ≤ q * R j + E := hr j
      _ ≤ q*(q^j*R 0+E/(1-q))+E := by gcongr
      _ = q^(j+1)*R 0+E/(1-q) := by
        rw [pow_succ]
        field_simp
        ring

theorem geom_upper (x : ℝ) (hx : 0≤x) (hx1 : x<1) (J : ℕ) :
    (∑ j ∈ Finset.range J, x^j) ≤ (1-x)⁻¹ := by
  have hp : 0<1-x := by linarith
  have h := geom_sum_mul_neg x J
  rw [← one_div]
  apply (le_div_iff₀ hp).mpr
  rw [h]
  exact sub_le_self _ (pow_nonneg hx _)

/-- Exact finite repair-budget inequality after the conditional expected
component bound has been proved. `R`: expected components minus one;
`E`: volume times the probability of any bad start. -/
theorem budget_stage_sum
    (R : ℕ → ℝ) {q E n η b : ℝ} (J : ℕ)
    (hq : 0≤q) (hq2 : q<1/2) (hE : 0≤E)
    (hη : 0<η) (hn : 0<n) (hb : 0≤b) (hR : 0≤R 0)
    (hr : ∀ j, R (j+1) ≤ q * R j + E) :
    (∑ j ∈ Finset.range J, b * R j / (n * η / 2^j)) ≤
      b*R 0/(n*η*(1-2*q)) + (b*E/(n*η*(1-q)))*((2:ℝ)^J-1) := by
  have hq1 : q<1 := by linarith
  have hp : 0 < n*η := mul_pos hn hη
  calc
    _ ≤ ∑ j ∈ Finset.range J,
          b * (q^j * R 0 + E/(1-q)) / (n * η / 2^j) := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        exact residual_bound R hq hq1 hE hr j
    _ = (b * R 0/(n*η)) * (∑ j ∈ Finset.range J, (2*q)^j)
         + (b*E/(n*η*(1-q))) * (∑ j ∈ Finset.range J, (2:ℝ)^j) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow]
      field_simp
      <;> ring
    _ ≤ _ := by
      have h2 := geom_sum_mul (2:ℝ) J
      have hgeom : (∑ j ∈ Finset.range J, (2:ℝ)^j) = 2^J-1 := by norm_num at h2; exact h2
      rw [hgeom]
      apply add_le_add_right
      have h1 := geom_upper (2*q) (by positivity) (by linarith) J
      calc
        _ ≤ b*R 0/(n*η) * (1-2*q)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp

end AABRepair
