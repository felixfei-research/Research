import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace TaggedExclusion
noncomputable section
abbrev box (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)
def Q (N : ℕ) (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (y : ℤ) :=
  ∑ h ∈ box N, (p h + (1-ρ)*p (-h)) * (g (y-h)-g y)
def a (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (y : ℤ) :=
  (ρ*p y+(1-ρ)*p (-y))*g y + (1-ρ)*p y*g (-y) -
  (1-2*ρ)*p y*(g (-y)-g y)
def extended (N : ℕ) (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (y : ℤ) :=
  if y=0 then -Q N p ρ g 0 else a p ρ g y

theorem a_simplify (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (y : ℤ) :
    a p ρ g y = (1-ρ)*(p y+p (-y))*g y + ρ*p y*g (-y) := by
  unfold a
  ring

theorem sum_reflect (N : ℕ) (f : ℤ → ℝ) :
    (∑ y ∈ box N, f (-y)) = ∑ y ∈ box N, f y := by
  classical
  refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
  · intro y hy
    change -y ∈ box N
    rw [Finset.mem_Icc] at hy ⊢
    omega
  · intro i _ j _ hij
    change -i = -j at hij
    omega
  · intro y hy
    refine ⟨-y, ?_, neg_neg _⟩
    rw [Finset.mem_Icc] at hy ⊢
    omega
  · intros
    rfl

theorem sum_a (N : ℕ) (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (hg : g 0=0) :
    (∑ y ∈ box N, a p ρ g y) = Q N p ρ g 0 := by
  simp_rw [a_simplify, Finset.sum_add_distrib]
  have he := sum_reflect N (fun y => ρ*p (-y)*g y)
  simp only [neg_neg] at he
  rw [he]
  rw [← Finset.sum_add_distrib]
  unfold Q
  rw [← sum_reflect N (fun h => (p h + (1-ρ)*p (-h))*(g (0-h)-g 0))]
  apply Finset.sum_congr rfl
  intro y _
  simp [hg]
  ring

theorem extended_mass_zero (N : ℕ) (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (hg : g 0=0) :
    (∑ y ∈ box N, extended N p ρ g y) = 0 := by
  classical
  have hz : (0:ℤ) ∈ box N := by simp [box]
  have haz : a p ρ g 0 = 0 := by simp [a_simplify,hg]
  have hs := sum_a N p ρ g hg
  have he : (∑ y ∈ (box N).erase 0, extended N p ρ g y) =
      ∑ y ∈ (box N).erase 0, a p ρ g y := by
    refine Finset.sum_congr rfl (fun y hy => ?_)
    simp [extended, (Finset.mem_erase.mp hy).1]
  rw [← Finset.sum_erase_add _ _ hz, he, show extended N p ρ g 0 = - Q N p ρ g 0 by simp [extended]]
  have ha := Finset.sum_erase_add (box N) (a p ρ g) hz
  linarith

theorem moment_bound (N : ℕ) (p : ℤ → ℝ) (ρ : ℝ) (g : ℤ → ℝ) (G : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hp : ∀ y, 0 ≤ p y)
    (hG : 0 ≤ G) (hg : ∀ y, |g y| ≤ G) :
    (∑ y ∈ box N, |(y:ℝ)| * |extended N p ρ g y|) ≤
      3*G*(∑ y ∈ box N, |(y:ℝ)| *p y) := by
  have hn (y : ℤ) : 0 ≤ (1-ρ)*(p y+p (-y)) :=
    mul_nonneg (sub_nonneg.mpr hρ') (add_nonneg (hp y) (hp (-y)))
  have ha (y : ℤ) : |a p ρ g y| ≤ G*(2*p y+p (-y)) := by
    rw [a_simplify]
    calc
      _ ≤ |(1-ρ)*(p y+p (-y))*g y| + |ρ*p y*g (-y)| := abs_add_le _ _
      _ ≤ ((1-ρ)*(p y+p (-y)))*G + (ρ*p y)*G := by
        simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hρ'),
          abs_of_nonneg (add_nonneg (hp y) (hp (-y))), abs_of_nonneg hρ, abs_of_nonneg (hp y)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hg y) (hn y))
          (mul_le_mul_of_nonneg_left (hg (-y)) (mul_nonneg hρ (hp y)))
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hG hρ) (hp (-y)), mul_nonneg hG (hp y)]
  have he (y : ℤ) : |(y:ℝ)| *|extended N p ρ g y| ≤ |(y:ℝ)| *(G*(2*p y+p (-y))) := by
    by_cases hy : y=0
    · simp [hy]
    · simp only [extended,if_neg hy]
      exact mul_le_mul_of_nonneg_left (ha y) (abs_nonneg _)
  refine le_trans (Finset.sum_le_sum (fun y _ => he y)) ?_
  have href : (∑ y ∈ box N, |(y:ℝ)| *p (-y)) = ∑ y ∈ box N, |(y:ℝ)| *p y := by
    simpa using sum_reflect N (fun y => |(y:ℝ)| *p y)
  calc
    _ = (2*G)*(∑ y ∈ box N, |(y:ℝ)| *p y) + G*(∑ y ∈ box N, |(y:ℝ)| *p (-y)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by rw [href]; ring_nf; exact le_rfl

#print axioms extended_mass_zero
#print axioms moment_bound
end
end TaggedExclusion
