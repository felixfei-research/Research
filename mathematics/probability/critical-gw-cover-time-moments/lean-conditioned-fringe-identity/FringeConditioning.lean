import FringeOrbit

open scoped ENNReal
namespace GWFringe

noncomputable def totalMass {n : ℕ} (p : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  weighted p (restrictWord (@Total n) (fun _ => 1))

noncomputable def treeMass {n : ℕ} (p : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  weighted p (restrictWord (fun (x : Fin (n+1) → ℕ) => Total x ∧ GoodWord x) (fun _ => 1))

theorem treeMass_mul_size {n : ℕ} (p : ℕ → ℝ≥0∞) :
    (n+1 : ℝ≥0∞) * treeMass (n := n) p = totalMass (n := n) p := by
  classical
  have H := restricted_orbit_count (n := n) p (fun _ => 1)
  unfold orbitSum at H
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at H
  unfold treeMass totalMass weighted at *
  rw [← ENNReal.tsum_mul_left]
  convert H using 1
  congr 1
  funext x
  by_cases hx : Total x ∧ GoodWord x
  · simp [restrictWord, hx, mul_comm]
  · simp [restrictWord, hx]

noncomputable def conditionedFringeExpectation {n : ℕ} (p : ℕ → ℝ≥0∞)
    (F : (Fin (n+1) → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
    weighted p (restrictWord (fun x => Total x ∧ GoodWord x) (orbitSum F)) / treeMass (n := n) p

theorem conditionedFringeExpectation_eq {n : ℕ} (p : ℕ → ℝ≥0∞)
    (F : (Fin (n+1) → ℕ) → ℝ≥0∞) :
    conditionedFringeExpectation p F =
      (n+1 : ℝ≥0∞) * weighted p (restrictWord Total F) / totalMass (n := n) p := by
  have hn : (n+1 : ℝ≥0∞) ≠ 0 := by simp
  have hnt : (n+1 : ℝ≥0∞) ≠ ∞ := by simp
  unfold conditionedFringeExpectation
  rw [restricted_orbit_count, ← treeMass_mul_size]
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hn) (Or.inl hnt)]
  calc
    _ = (n+1 : ℝ≥0∞) * (n+1 : ℝ≥0∞)⁻¹ *
      (weighted p (restrictWord Total F) * (treeMass (n := n) p)⁻¹) := by
      rw [ENNReal.mul_inv_cancel hn hnt, one_mul]
    _ = _ := by ac_rfl

#print axioms treeMass_mul_size
#print axioms conditionedFringeExpectation_eq
end GWFringe
