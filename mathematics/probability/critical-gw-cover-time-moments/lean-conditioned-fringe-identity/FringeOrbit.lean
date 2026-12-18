import FringeRotation

open scoped BigOperators ENNReal
namespace GWFringe

noncomputable def restrictWord {W : Type*} (P : W → Prop) (F : W → ℝ≥0∞) (x : W) : ℝ≥0∞ :=
  by classical exact if P x then F x else 0

noncomputable def orbitSum {n : ℕ} (F : (Fin (n+1) → ℕ) → ℝ≥0∞)
    (x : Fin (n+1) → ℕ) : ℝ≥0∞ := ∑ s, F (rotate x s)

theorem orbitSum_rotate {n : ℕ} (F : (Fin (n+1) → ℕ) → ℝ≥0∞)
    (x : Fin (n+1) → ℕ) (s : Fin (n+1)) :
    orbitSum F (rotate x s) = orbitSum F x := by
  unfold orbitSum
  simp_rw [rotate_comp]
  exact Equiv.sum_comp (Equiv.addLeft s) (fun s => F (rotate x s))

theorem orbit_restriction {n : ℕ} (F : (Fin (n+1) → ℕ) → ℝ≥0∞)
    (x : Fin (n+1) → ℕ) :
    (∑ s, restrictWord (fun y => Total y ∧ GoodWord y) (orbitSum F) (rotate x s)) =
      restrictWord Total (orbitSum F) x := by
  classical
  by_cases hx : Total x
  · obtain ⟨s,hs,hu⟩ := unique_good_rotation hx
    rw [Finset.sum_eq_single s]
    · simp [restrictWord, hx, (total_rotate x s).mpr hx, hs, orbitSum_rotate]
    · intro t _ ht
      simp [restrictWord, show ¬ GoodWord (rotate x t) from fun h => ht (hu t h)]
    · simp
  · simp [restrictWord, total_rotate, hx]

theorem weighted_orbitSum {n : ℕ} (p : ℕ → ℝ≥0∞)
    (F : (Fin (n+1) → ℕ) → ℝ≥0∞) :
    (∑' x, wordWeight p x * orbitSum F x) =
      (n+1 : ℝ≥0∞) * ∑' x, wordWeight p x * F x := by
  unfold orbitSum
  simp_rw [Finset.mul_sum]
  simp only [← tsum_fintype (L := SummationFilter.unconditional _)]
  rw [ENNReal.tsum_comm]
  simp_rw [rotate, weighted_tsum_perm]
  simp

end GWFringe

namespace GWFringe
open scoped ENNReal

noncomputable def weighted {I : Type*} [Fintype I] (p : ℕ → ℝ≥0∞)
    (F : (I → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, wordWeight p x * F x

theorem restricted_orbit_count {n : ℕ} (p : ℕ → ℝ≥0∞)
    (F : (Fin (n+1) → ℕ) → ℝ≥0∞) :
    weighted p (restrictWord (fun y => Total y ∧ GoodWord y) (orbitSum F)) =
      weighted p (restrictWord Total F) := by
  classical
  let A := restrictWord (fun y : Fin (n+1) → ℕ => Total y ∧ GoodWord y) (orbitSum F)
  have h1 : orbitSum A = restrictWord Total (orbitSum F) := by
    funext x
    exact orbit_restriction F x
  have h2 : orbitSum (restrictWord Total F) = restrictWord Total (orbitSum F) := by
    funext x
    by_cases hx : Total x <;> simp [orbitSum, restrictWord, total_rotate, hx]
  have H : orbitSum A = orbitSum (restrictWord Total F) := h1.trans h2.symm
  have J := congrArg (weighted p) H
  unfold weighted at J ⊢
  rw [weighted_orbitSum, weighted_orbitSum] at J
  have h0 : (n+1 : ℝ≥0∞) ≠ 0 := by simp
  have ht : (n+1 : ℝ≥0∞) ≠ ∞ := by simp
  have E := congrArg (fun y : ℝ≥0∞ => (n+1 : ℝ≥0∞)⁻¹ * y) J
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul] using E

#print axioms restricted_orbit_count
end GWFringe
