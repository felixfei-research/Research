import XYRadial
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
open Finset
namespace MarginalXY

def square (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (c.1-r) (c.1+r)).product (Icc (c.2-r) (c.2+r))

lemma card_square (c : ℤ × ℤ) (r : ℕ) : (square c r).card = (2*r+1)^2 := by
  unfold square
  change #((Icc (c.1-r) (c.1+r)) ×ˢ (Icc (c.2-r) (c.2+r))) = _
  rw [card_product, Int.card_Icc, Int.card_Icc]
  have h (a : ℤ) : (a+(r:ℤ)+1-(a-r)).toNat = 2*r+1 := by omega
  rw [h,h,pow_two]

theorem planar_site_count {ι : Type*} (s : Finset ι) (pos : ι → ℤ × ℤ)
    (hinj : Set.InjOn pos (s : Set ι)) (c : ℤ × ℤ) (r : ℕ)
    (h : ∀ i ∈ s, |(pos i).1-c.1| ≤ r ∧ |(pos i).2-c.2| ≤ r) :
    s.card ≤ (2*r+1)^2 := by
  rw [← card_square c r]
  apply Finset.card_le_card_of_injOn pos _ hinj
  intro i hi
  have h₁ := abs_le.mp (h i hi).1
  have h₂ := abs_le.mp (h i hi).2
  change pos i ∈ (Icc (c.1-r) (c.1+r)) ×ˢ (Icc (c.2-r) (c.2+r))
  simp only [Finset.mem_product,Finset.mem_Icc]
  omega

#print axioms planar_site_count
end MarginalXY
