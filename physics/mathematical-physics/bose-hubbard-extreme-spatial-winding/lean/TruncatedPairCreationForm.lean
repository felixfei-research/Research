import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

open scoped BigOperators InnerProductSpace

namespace WindingTwoCopy

noncomputable section

/-- A truncated two-oscillator vector, indexed by occupations 0,…,m.
Only the finite sums below are used. -/
def pairRaiseTerm (ψ : ℕ→ℕ→ℂ) (n k : ℕ) : ℝ :=
  2*Real.sqrt ((n:ℝ)+1)*Real.sqrt ((k:ℝ)+1)*
    ⟪ψ (n+1) (k+1),ψ n k⟫_ℝ

def pairForm (m : ℕ) (ψ : ℕ→ℕ→ℂ) : ℝ :=
  ∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m, pairRaiseTerm ψ n k

def diagonalForm (m : ℕ) (ψ : ℕ→ℕ→ℂ) : ℝ :=
  ∑ n ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),
    ((n:ℝ)+(k:ℝ)+1)*‖ψ n k‖^2

theorem term_abs_bound (ψ : ℕ→ℕ→ℂ) (n k : ℕ) :
    |pairRaiseTerm ψ n k| ≤
      ((n:ℝ)+1)*‖ψ (n+1) (k+1)‖^2 +
      ((k:ℝ)+1)*‖ψ n k‖^2 := by
  let a := Real.sqrt ((n:ℝ)+1)
  let b := Real.sqrt ((k:ℝ)+1)
  let x := ‖ψ (n+1) (k+1)‖
  let y := ‖ψ n k‖
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  have hsA : a^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hsB : b^2=(k:ℝ)+1 := Real.sq_sqrt (by positivity)
  have h := abs_real_inner_le_norm (ψ (n+1) (k+1)) (ψ n k)
  change |⟪ψ (n+1) (k+1),ψ n k⟫_ℝ|≤x*y at h
  have hmul := mul_le_mul_of_nonneg_left h (show 0≤2*a*b by positivity)
  have hsq := sq_nonneg (a*x-b*y)
  have he : |pairRaiseTerm ψ n k|=
      (2*a*b)*|⟪ψ (n+1) (k+1),ψ n k⟫_ℝ| := by
    unfold pairRaiseTerm
    change |2*a*b*⟪ψ (n+1) (k+1),ψ n k⟫_ℝ|=_
    rw [abs_mul,abs_of_nonneg (show 0≤2*a*b by positivity)]
  rw [he]
  change _≤((n:ℝ)+1)*x^2+((k:ℝ)+1)*y^2
  rw [← hsA,← hsB]
  nlinarith only [hmul,hsq]

theorem shift_sum_le (m : ℕ) (f : ℕ→ℝ) (hf : ∀ n,0≤f n) :
    (∑ n ∈ Finset.range m,f (n+1)) ≤ ∑ n ∈ Finset.range (m+1),f n := by
  rw [Finset.sum_range_succ']
  linarith only [hf 0]

theorem grow_sum_le (m : ℕ) (f : ℕ→ℝ) (hf : ∀ n,0≤f n) :
    (∑ n ∈ Finset.range m,f n) ≤ ∑ n ∈ Finset.range (m+1),f n := by
  rw [Finset.sum_range_succ]
  linarith only [hf m]

theorem shifted_double_sum_le (m : ℕ) (f : ℕ→ℕ→ℝ) (hf : ∀ n k,0≤f n k) :
    (∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m,f (n+1) (k+1)) ≤
      ∑ n ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),f n k := by
  calc
    _≤∑ n ∈ Finset.range m, ∑ k ∈ Finset.range (m+1),f (n+1) k :=
      Finset.sum_le_sum (fun n _=>shift_sum_le m (f (n+1)) (hf (n+1)))
    _≤_ := shift_sum_le m (fun n=>∑ k ∈ Finset.range (m+1),f n k)
      (fun n=>Finset.sum_nonneg fun k _=>hf n k)

theorem grown_double_sum_le (m : ℕ) (f : ℕ→ℕ→ℝ) (hf : ∀ n k,0≤f n k) :
    (∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m,f n k) ≤
      ∑ n ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),f n k := by
  calc
    _≤∑ n ∈ Finset.range m, ∑ k ∈ Finset.range (m+1),f n k :=
      Finset.sum_le_sum (fun n _=>grow_sum_le m (f n) (hf n))
    _≤_ := grow_sum_le m (fun n=>∑ k ∈ Finset.range (m+1),f n k)
      (fun n=>Finset.sum_nonneg fun k _=>hf n k)

/-- Exact finite-cutoff pair-creation plus pair-annihilation form bound.
The coefficient n₁+n₂+1 is independent of the cutoff. -/
theorem pair_form_bound (m : ℕ) (ψ : ℕ→ℕ→ℂ) :
    |pairForm m ψ|≤diagonalForm m ψ := by
  let A := fun n k : ℕ=>((n:ℝ))*‖ψ n k‖^2
  let B := fun n k : ℕ=>((k:ℝ)+1)*‖ψ n k‖^2
  have hA : ∀ n k,0≤A n k := by intro n k; unfold A; positivity
  have hB : ∀ n k,0≤B n k := by intro n k; unfold B; positivity
  unfold pairForm
  calc
    _≤∑ n ∈ Finset.range m, |∑ k ∈ Finset.range m,pairRaiseTerm ψ n k| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m,|pairRaiseTerm ψ n k| :=
      Finset.sum_le_sum (fun n _=>Finset.abs_sum_le_sum_abs _ _)
    _≤∑ n ∈ Finset.range m, ∑ k ∈ Finset.range m,
        (A (n+1) (k+1)+B n k) := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum
      intro k _
      simpa [A,B] using term_abs_bound ψ n k
    _=(∑ n ∈ Finset.range m,∑ k ∈ Finset.range m,A (n+1) (k+1))+
        (∑ n ∈ Finset.range m,∑ k ∈ Finset.range m,B n k) := by
      simp_rw [Finset.sum_add_distrib]
    _≤(∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),A n k)+
        (∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),B n k) :=
      add_le_add (shifted_double_sum_le m A hA) (grown_double_sum_le m B hB)
    _=diagonalForm m ψ := by
      unfold diagonalForm
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro k _
      unfold A B
      ring

def onsite (U μ : ℝ) (n : ℕ) : ℝ := U/2*(n:ℝ)*((n:ℝ)-1)-μ*(n:ℝ)

def twoCopyEnergy (m : ℕ) (U μ J : ℝ) (ψ : ℕ→ℕ→ℂ) : ℝ :=
  (∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),
    (onsite U μ n+onsite U μ k)*‖ψ n k‖^2)-2*J*pairForm m ψ

/-- The exact confining lower form of the doubled, truncated oscillator
in the manuscript. The off-diagonal term is pair creation/annihilation,
not ordinary hopping. -/
theorem two_copy_confining_form (m : ℕ) (U μ J : ℝ) (hJ : 0≤J)
    (ψ : ℕ→ℕ→ℂ) :
    (∑ n ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1),
      (onsite U μ n+onsite U μ k-2*J*((n:ℝ)+(k:ℝ)+1))*‖ψ n k‖^2)
      ≤twoCopyEnergy m U μ J ψ := by
  have h := (le_abs_self (pairForm m ψ)).trans (pair_form_bound m ψ)
  unfold twoCopyEnergy diagonalForm at *
  have he :
      (∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),
        (onsite U μ n+onsite U μ k-2*J*((n:ℝ)+(k:ℝ)+1))*‖ψ n k‖^2) =
        (∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),
          (onsite U μ n+onsite U μ k)*‖ψ n k‖^2)-
        2*J*(∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),
          ((n:ℝ)+(k:ℝ)+1)*‖ψ n k‖^2) := by
    calc
      _=∑ n ∈ Finset.range (m+1),∑ k ∈ Finset.range (m+1),
        ((onsite U μ n+onsite U μ k)*‖ψ n k‖^2-
          (2*J)*(((n:ℝ)+(k:ℝ)+1)*‖ψ n k‖^2)) := by
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _=_ := by simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (show 0≤2*J by positivity)]

end
end WindingTwoCopy
