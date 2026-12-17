import FourthPowerOperator
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def symPower (n : ℕ) (a b : ℂ) (j : Fin (n+1)) : ℂ :=
  (Real.sqrt (n.choose j.val) : ℂ) * a^(n-j.val) * b^j.val

theorem symPower_unit (n : ℕ) (a b : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1) :
    ∑ j : Fin (n+1), Complex.normSq (symPower n a b j) = 1 := by
  have hsum : (∑ j : Fin (n+1), Complex.normSq (symPower n a b j)) =
      ∑ j ∈ Finset.range (n+1),
        Complex.normSq b ^ j * Complex.normSq a ^ (n-j) * (n.choose j : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    unfold symPower
    simp only [Complex.normSq_mul,map_pow Complex.normSq,Complex.normSq_ofReal]
    rw [← pow_two,Real.sq_sqrt (by positivity)]
    ring
  rw [hsum,← add_pow (Complex.normSq b) (Complex.normSq a),add_comm,h,one_pow]

def UnitVector {ι : Type*} [Fintype ι] (u : ι → ℂ) : Prop :=
  ∑ i, Complex.normSq (u i) = 1

def productVector {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) : ι × κ → ℂ :=
  fun j => u j.1 * v j.2

def rankOne {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  fun j k => v j * (starRingEnd ℂ) (v k)

def productProjectors (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  {P | ∃ (u : ι → ℂ) (v : κ → ℂ),
    UnitVector u ∧ UnitVector v ∧ P = rankOne (productVector u v)}

def separableStates (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Set (Matrix (ι × κ) (ι × κ) ℂ) :=
  convexHull ℝ (productProjectors ι κ)

noncomputable def groupedPowerProjector (r : ℕ) (a b : ℂ) :
    Matrix (Fin (r+1) × Fin ((4-r)+1)) (Fin (r+1) × Fin ((4-r)+1)) ℂ :=
  rankOne (productVector (symPower r a b) (symPower (4-r) a b))

/-- This is the positive inclusion of the entire convex hull of identically
prepared fourth powers, in either the 2×4 or the 3×3 grouped state space. -/
theorem grouped_momentHull_subset_separable (r : ℕ) :
    convexHull ℝ {P | ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      P = groupedPowerProjector r a b} ⊆
      separableStates (Fin (r+1)) (Fin ((4-r)+1)) := by
  apply convexHull_mono
  rintro P ⟨a,b,hab,rfl⟩
  exact ⟨symPower r a b,symPower (4-r) a b,
    symPower_unit r a b hab,symPower_unit (4-r) a b hab,rfl⟩

#print axioms symPower_unit
#print axioms grouped_momentHull_subset_separable
end ChenDokovic
