import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open Polynomial
noncomputable section
namespace ChenDokovic

def ArcBound (n : ℕ) (p : Polynomial (Polynomial ℝ)) : Prop :=
  ∀ j : ℕ, (p.coeff j).natDegree ≤ n

theorem arcBound_mono {p : Polynomial (Polynomial ℝ)} {n m : ℕ}
    (hp : ArcBound n p) (h : n ≤ m) : ArcBound m p :=
  fun j => (hp j).trans h

theorem arcBound_C (q : Polynomial ℝ) : ArcBound q.natDegree (C q) := by
  intro j
  by_cases hj : j=0
  · subst j; simp
  · simp [coeff_C, hj]

theorem arcBound_X : ArcBound 0 (X : Polynomial (Polynomial ℝ)) := by
  intro j
  by_cases hj : j=1
  · subst j; simp
  · simp [coeff_X, Ne.symm hj]

theorem arcBound_zero (n : ℕ) : ArcBound n 0 := by intro j; simp

theorem arcBound_one : ArcBound 0 (1 : Polynomial (Polynomial ℝ)) := by
  simpa using arcBound_C (1 : Polynomial ℝ)

theorem arcBound_add {p q : Polynomial (Polynomial ℝ)} {n m : ℕ}
    (hp : ArcBound n p) (hq : ArcBound m q) : ArcBound (max n m) (p+q) := by
  intro j
  rw [coeff_add]
  exact (natDegree_add_le (p.coeff j) (q.coeff j)).trans (max_le_max (hp j) (hq j))

theorem arcBound_mul {p q : Polynomial (Polynomial ℝ)} {n m : ℕ}
    (hp : ArcBound n p) (hq : ArcBound m q) : ArcBound (n+m) (p*q) := by
  intro j
  rw [coeff_mul]
  exact (natDegree_sum_le_of_forall_le _ _ fun x hx =>
    natDegree_mul_le.trans (Nat.add_le_add (hp x.1) (hq x.2)))

theorem arcBound_pow {p : Polynomial (Polynomial ℝ)} {n : ℕ}
    (hp : ArcBound n p) (k : ℕ) : ArcBound (n*k) (p^k) := by
  induction k with
  | zero => simpa using arcBound_one
  | succ k hk => simpa [pow_succ,Nat.mul_succ] using arcBound_mul hk hp

theorem arcBound_sum {I : Type*} (s : Finset I) (f : I→Polynomial (Polynomial ℝ))
    (n : ℕ) (hf : ∀ i∈s, ArcBound n (f i)) : ArcBound n (∑ i∈s, f i) := by
  classical
  intro j
  rw [finset_sum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ (fun i hi => hf i hi j)

theorem arcBound_lead {p : Polynomial (Polynomial ℝ)} {n : ℕ} (hp : ArcBound n p) :
    p.trailingCoeff.natDegree ≤ n := hp _

#print axioms arcBound_mul
#print axioms arcBound_pow
#print axioms arcBound_sum
#print axioms arcBound_lead
end ChenDokovic
