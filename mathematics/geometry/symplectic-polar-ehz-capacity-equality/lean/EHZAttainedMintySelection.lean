import EHZMintyPrerequisites
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
Source-only finite-dimensional existence and uniqueness of the Minty
selection for a continuous nonnegative convex energy vanishing at zero.
The minimizer is attained on a genuine compact closed ball. Its supporting
inequality follows from the convex segment and a scalar positivity test,
without assuming that the energy has a derivative.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn
section AttainedMinty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem linear_coefficient_nonnegative {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra hna
  have ha : a < 0 := lt_of_not_ge hna
  let r : ℝ := (-a) / (b + 1)
  have hden : 0 < b + 1 := by linarith
  have hr : 0 < r := div_pos (neg_pos.mpr ha) hden
  let t : ℝ := min 1 r
  have ht : 0 < t := lt_min zero_lt_one hr
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : t ≤ r := min_le_right _ _
  have hre : r * (b + 1) = -a := div_mul_cancel₀ _ hden.ne'
  have htle : t * (b + 1) ≤ -a := by
    rw [← hre]
    exact mul_le_mul_of_nonneg_right htr hden.le
  have htb : t * b < -a := by
    exact (mul_lt_mul_of_pos_left (by linarith : b < b + 1) ht).trans_le htle
  have hneg : a + t * b < 0 := by linarith only [htb]
  have hh := mul_neg_of_pos_of_neg ht hneg
  nlinarith only [h t ht ht1, hh]

private theorem exists_global_prox_minimum [FiniteDimensional ℝ E]
    (H : E → ℝ) (hH : Continuous H) (hNonneg : ∀ v, 0 ≤ H v)
    (hZero : H 0 = 0) (x : E) :
    ∃ u : E, ∀ v : E, H u + ‖u - x‖ ^ 2 / 2 ≤ H v + ‖v - x‖ ^ 2 / 2 := by
  let Q : E → ℝ := fun v => H v + ‖v - x‖ ^ 2 / 2
  let R : ℝ := ‖x‖ + 1
  have hQ : Continuous Q := by
    change Continuous (fun v : E => H v + ‖v - x‖ ^ (2 : ℕ) / 2)
    fun_prop
  have hZeroMem : (0 : E) ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    dsimp only [R]
    linarith
  obtain ⟨u, hu, hMin⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨0, hZeroMem⟩ hQ.continuousOn
  refine ⟨u, fun v => ?_⟩
  change Q u ≤ Q v
  by_cases hv : v ∈ Metric.closedBall x R
  · exact hMin hv
  · have hv' : ¬ ‖v - x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
    have hlt : R < ‖v - x‖ := lt_of_not_ge hv'
    have hnorm : ‖x‖ ≤ ‖v - x‖ := by
      dsimp only [R] at hlt
      linarith
    have hs := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    have hQ0 : Q 0 = ‖x‖ ^ 2 / 2 := by simp [Q, hZero]
    refine (hMin hZeroMem).trans ?_
    rw [hQ0]
    change ‖x‖ ^ 2 / 2 ≤ H v + ‖v - x‖ ^ 2 / 2
    linarith only [hs, hNonneg v]

private theorem supports_of_global_prox_minimum
    (H : E → ℝ) (hC : ConvexOn ℝ (Set.univ : Set E) H) (x u : E)
    (hMin : ∀ v : E, H u + ‖u - x‖ ^ 2 / 2 ≤ H v + ‖v - x‖ ^ 2 / 2) :
    Supports H u (x - u) := by
  intro v
  have hL : 0 ≤ H v - H u - ⟪x - u, v - u⟫_ℝ := by
    apply linear_coefficient_nonnegative (b := ‖v - u‖ ^ 2 / 2) (by positivity)
    intro t ht ht1
    let z := (1 - t) • u + t • v
    have hCz : H z ≤ (1 - t) * H u + t * H v := by
      have huU : u ∈ (Set.univ : Set E) := Set.mem_univ u
      have hvU : v ∈ (Set.univ : Set E) := Set.mem_univ v
      have ha : (0 : ℝ) ≤ (1 : ℝ) - t := sub_nonneg.mpr ht1
      have hb : (0 : ℝ) ≤ t := ht.le
      have hab : ((1 : ℝ) - t) + t = 1 := sub_add_cancel 1 t
      have hc : H (((1 : ℝ) - t) • u + t • v) ≤
          ((1 : ℝ) - t) • H u + t • H v := hC.2 huU hvU ha hb hab
      simpa only [z, smul_eq_mul] using hc
    have hz : z - x = (u - x) + t • (v - u) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hInner : ⟪u - x, v - u⟫_ℝ = -⟪x - u, v - u⟫_ℝ := by
      rw [show u - x = -(x - u) by abel, inner_neg_left]
    have hSq : ‖z - x‖ ^ 2 =
        ‖u - x‖ ^ 2 - 2 * t * ⟪x - u, v - u⟫_ℝ + t ^ 2 * ‖v - u‖ ^ 2 := by
      rw [hz, norm_add_sq_real, real_inner_smul_right, hInner, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hM := hMin z
    rw [hSq] at hM
    nlinarith only [hM, hCz]
  linarith only [hL]

/-- The real graph \(\{(u,p):p\in\partial H(u)\}\) meets every affine Minty
fiber \(x=u+p\). The quadratic objective is optimized, not assumed. -/
theorem exists_minty_support [FiniteDimensional ℝ E]
    (H : E → ℝ) (hH : Continuous H) (hC : ConvexOn ℝ (Set.univ : Set E) H)
    (hNonneg : ∀ v, 0 ≤ H v) (hZero : H 0 = 0) (x : E) :
    ∃ u : E, Supports H u (x - u) := by
  obtain ⟨u, hu⟩ := exists_global_prox_minimum H hH hNonneg hZero x
  exact ⟨u, supports_of_global_prox_minimum H hC x u hu⟩

/-- Literal uniqueness in a Minty fiber. This relies on two full squared
objective gaps, not an assumed selected inverse or differentiability. -/
theorem minty_support_unique (H : E → ℝ) (x : E) {u v : E}
    (hu : Supports H u (x - u)) (hv : Supports H v (x - v)) : u = v := by
  have hu' := minty_objective_gap_of_supports H hu v
  have hv' := minty_objective_gap_of_supports H hv u
  have hsq : ‖v - u‖ ^ 2 = 0 := by
    nlinarith only [hu', hv', sq_nonneg ‖v - u‖, sq_nonneg ‖u - v‖]
  have hnorm : ‖v - u‖ = 0 := by
    by_contra hz
    linarith only [hsq, sq_pos_of_ne_zero hz]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- An everywhere defined real Minty selection with exact uniqueness for any
point of the full graph. This is the pair used by the quarter-turn bridge. -/
theorem exists_unique_minty_selection [FiniteDimensional ℝ E]
    (H : E → ℝ) (hH : Continuous H) (hC : ConvexOn ℝ (Set.univ : Set E) H)
    (hNonneg : ∀ v, 0 ≤ H v) (hZero : H 0 = 0) :
    ∃ P : E → E, (∀ x, Supports H (P x) (x - P x)) ∧
      (∀ x u p, Supports H u p → u + p = x → u = P x) := by
  classical
  choose P hP using fun x => exists_minty_support H hH hC hNonneg hZero x
  refine ⟨P, hP, ?_⟩
  intro x u p hup hsum
  have hp : p = x - u := by rw [← hsum]; abel
  rw [hp] at hup
  exact minty_support_unique H x hup (hP x)

end AttainedMinty
end EHZQuarterTurn

#print axioms EHZQuarterTurn.exists_minty_support
#print axioms EHZQuarterTurn.minty_support_unique
#print axioms EHZQuarterTurn.exists_unique_minty_selection
