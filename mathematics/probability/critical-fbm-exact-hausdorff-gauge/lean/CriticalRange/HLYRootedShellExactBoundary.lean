import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Actual rooted shell separation and strict support budget

At a given scale R each new ball has radius R/4, each matched
inner radius is positive, and the old set is R-separated.
The anchor contributes its own root step at scale s(0).
-/

open scoped BigOperators

namespace CriticalRange
noncomputable section

theorem hly_rooted_shell_nonparent_distance {I V : Type*} [PseudoMetricSpace V]
    (old new : I → V) {R : ℝ}
    (hSep : Pairwise (fun i j => R ≤ dist (old i) (old j)))
    (hOuter : ∀ j, dist (new j) (old j) ≤ R/4)
    {i j : I} (hij : i ≠ j) :
    3*R/4 ≤ dist (new i) (old j) := by
  have h := hSep hij
  have ht := dist_triangle (old i) (new i) (old j)
  rw [dist_comm (old i) (new i)] at ht
  linarith [hOuter i]

theorem hly_rooted_shell_distinct_placement_balls {I V : Type*} [PseudoMetricSpace V]
    (old : I → V) {R : ℝ} (hR : 0 < R)
    (hSep : Pairwise (fun i j => R ≤ dist (old i) (old j)))
    {i j : I} (hij : i ≠ j) :
    Disjoint (Metric.closedBall (old i) (R/4)) (Metric.closedBall (old j) (R/4)) := by
  refine Set.disjoint_left.2 (fun x hxi hxj => ?_)
  have hd := hSep hij
  have ht := dist_triangle_right (old i) (old j) x
  rw [dist_comm (old i) x,dist_comm (old j) x] at ht
  exact (not_lt_of_ge hd) (lt_of_le_of_lt ht (by
    have hu : dist x (old i) ≤ R/4 := hxi
    have hv : dist x (old j) ≤ R/4 := hxj
    linarith))

theorem hly_rooted_shell_unique_nearest_and_next_spacing {I V : Type*} [PseudoMetricSpace V]
    (old new : I → V) {R S : ℝ} (hR : 0 < R) (hS : S ≤ R/8)
    (hSep : Pairwise (fun i j => R ≤ dist (old i) (old j)))
    (hOuter : ∀ j, dist (new j) (old j) ≤ R/4)
    (hInner : ∀ j, S ≤ dist (new j) (old j)) :
    (∀ i j, i ≠ j → dist (new i) (old i) < dist (new i) (old j)) ∧
    Pairwise (fun i j : I ⊕ I => S ≤
      dist (i.elim old new) (j.elim old new)) := by
  refine ⟨?_,?_⟩
  · intro i j hij
    have h := hly_rooted_shell_nonparent_distance old new hSep hOuter hij
    linarith [hOuter i]
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hi : i ≠ j := fun h => hij (congrArg Sum.inl h)
        exact (show S ≤ R by linarith).trans (hSep hi)
      | inr j =>
        change S ≤ dist (old i) (new j)
        rw [dist_comm]
        by_cases hi : j=i
        · subst j
          exact hInner i
        · exact (show S ≤ 3*R/4 by linarith).trans
            (hly_rooted_shell_nonparent_distance old new hSep hOuter hi)
    | inr i =>
      cases j with
      | inl j =>
        by_cases hi : i=j
        · subst j
          exact hInner i
        · exact (show S ≤ 3*R/4 by linarith).trans
            (hly_rooted_shell_nonparent_distance old new hSep hOuter hi)
      | inr j =>
        have hi : i ≠ j := fun h => hij (congrArg Sum.inr h)
        have h₁ := dist_triangle (old i) (new i) (old j)
        have h₂ := dist_triangle (new i) (new j) (old j)
        rw [dist_comm (old i) (new i)] at h₁
        change S ≤ dist (new i) (new j)
        linarith [hSep hi,hOuter i,hOuter j]

theorem hly_rooted_actual_shell_support_budget {V : Type*} [NormedAddCommGroup V]
    (s : ℕ → ℝ) (hPos : ∀ k, 0 ≤ s k) (hStep : ∀ k, s (k+1) ≤ s k/8)
    (z : ℕ → V) (hRoot : ‖z 0‖ ≤ s 0/4) (q : ℕ)
    (hEdge : ∀ k < q, dist (z (k+1)) (z k) ≤ s k/4) :
    ‖z q‖ ≤ (15/28 : ℝ)*s 0 := by
  have hGeo (m : ℕ) : (∑ k ∈ Finset.range m, s k) + (8/7 : ℝ)*s m ≤
      (8/7 : ℝ)*s 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [hStep m]
  have hPath (m : ℕ) (hm : m ≤ q) :
      ‖z m‖ ≤ s 0/4 + (∑ k ∈ Finset.range m, s k)/4 := by
    induction m with
    | zero => simpa using hRoot
    | succ m ih =>
      have hm' : m < q := Nat.lt_of_succ_le hm
      have ht : ‖z (m+1)‖ ≤ dist (z (m+1)) (z m) + ‖z m‖ := by
        simpa only [dist_zero_right] using dist_triangle (z (m+1)) (z m) 0
      rw [Finset.sum_range_succ]
      linarith [ih hm'.le,hEdge m hm']
  have hq := hPath q le_rfl
  linarith [hGeo q,hPos q]

/-- Depth one already rules out the printed intermediate R/3
bound: the positive root and its first child use the same outer scale. -/
theorem hly_rooted_shell_anchorless_radius_counterexample {R S : ℝ}
    (hR : 0 < R) (hS : S ≤ R/8) :
    ∃ x y : ℝ, S ≤ |x| ∧ |x| < R/4 ∧
      S ≤ dist y x ∧ dist y x < R/4 ∧ R/3 < |y| := by
  refine ⟨3*R/16,3*R/8,?_⟩
  have hx : (0 : ℝ) ≤ 3*R/16 := by linarith
  have hy : (0 : ℝ) ≤ 3*R/8 := by linarith
  have hz : (0 : ℝ) ≤ 3*R/8-3*R/16 := by linarith
  simp only [Real.dist_eq,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end
end CriticalRange
