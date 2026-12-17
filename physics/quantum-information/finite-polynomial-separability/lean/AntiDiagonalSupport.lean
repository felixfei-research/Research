import SupportSummands
import HankelGeometry
import ProjectiveQubit

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def coordDiff {ι : Type*} [DecidableEq ι]
    (s : ι → ℂ) (j k : ι) (l : ι) : ℂ :=
  (if l=j then (s j)⁻¹ else 0) - (if l=k then (s k)⁻¹ else 0)

theorem coordDiff_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s v : ι → ℂ) (j k : ι) :
    (∑ l, coordDiff s j k l*v l) = v j/s j-v k/s k := by
  unfold coordDiff
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [div_eq_mul_inv,mul_comm]

/-- Matrix support in the subspace whose normalized coordinates only
depend on the Hankel anti-diagonal, in an arbitrary index shape. -/
noncomputable def supportedOnAntiDiagonals {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℂ) (grade : ι → α) (M : Matrix ι ι ℂ) : Prop :=
  ∀ j k : ι, grade j=grade k → supportProbe (coordDiff s j k) M=0

theorem positive_summands_antidiagonal {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : ι → ℂ) (grade : ι → α) (r : κ → ℝ) (v : κ → ι → ℂ)
    (hr : ∀ i, 0 ≤ r i)
    (h : supportedOnAntiDiagonals s grade (∑ i, r i • rankOne (v i)))
    (i : κ) (hi : 0 < r i) :
    ∀ j k, grade j=grade k → v i j/s j=v i k/s k := by
  intro j k hjk
  have hz := positive_summands_in_support (coordDiff s j k) r v hr (h j k hjk) i hi
  rw [coordDiff_pair] at hz
  exact sub_eq_zero.mp hz

theorem rankOne_supported_of_equal_coords {ι α : Type*}
    [Fintype ι] [DecidableEq ι]
    (s : ι → ℂ) (grade : ι → α) (v : ι → ℂ)
    (h : ∀ j k, grade j=grade k → v j/s j=v k/s k) :
    supportedOnAntiDiagonals s grade (rankOne v) := by
  intro j k hjk
  rw [supportProbe_rankOne,coordDiff_pair,h j k hjk,sub_self]
  simp

#print axioms positive_summands_antidiagonal
#print axioms rankOne_supported_of_equal_coords
end ChenDokovic
