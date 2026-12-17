import GroupedAtoms
import Mathlib.Analysis.Convex.Combination

namespace ChenDokovic
open scoped BigOperators Matrix

local notation "cc" => (starRingEnd ℂ)
noncomputable def supportProbe {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (M : Matrix ι ι ℂ) : ℂ :=
  ∑ j, ∑ k, a j * M j k * cc (a k)

theorem supportProbe_rankOne {ι : Type*} [Fintype ι]
    (a v : ι → ℂ) :
    supportProbe a (rankOne v) = (Complex.normSq (∑ j, a j * v j) : ℂ) := by
  let w := ∑ j, a j * v j
  have hw : cc w = ∑ j, cc (v j) * cc (a j) := by
    unfold w
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,mul_comm]
  rw [show (∑ j, a j*v j)=w from rfl]
  unfold supportProbe
  rw [← Complex.mul_conj w,hw]
  dsimp [w]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold rankOne
  ring

theorem supportProbe_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (r : κ → ℝ) (M : κ → Matrix ι ι ℂ) :
    supportProbe a (∑ i, r i • M i) = ∑ i, (r i : ℂ)*supportProbe a (M i) := by
  unfold supportProbe
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ j, ∑ i, ∑ k, a j * ((r i : ℂ) * M i j k) * cc (a k) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, a j * ((r i : ℂ) * M i j k) * cc (a k) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- If a mixture of rank-one projectors annihilates a support test, every
summand with strictly positive weight lies in that same kernel. The
conclusion is true simultaneously for arbitrary such linear probes. -/
theorem positive_summands_in_support {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (r : κ → ℝ) (v : κ → ι → ℂ)
    (hr : ∀ i, 0 ≤ r i)
    (hz : supportProbe a (∑ i, r i • rankOne (v i)) = 0)
    (i : κ) (hi : 0 < r i) :
    ∑ j, a j * v i j = 0 := by
  rw [supportProbe_sum_smul] at hz
  simp_rw [supportProbe_rankOne] at hz
  have hf : (∑ j, r j * Complex.normSq (∑ k, a k * v j k)) = 0 := by
    exact_mod_cast hz
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (hr j) (Complex.normSq_nonneg _))).mp hf i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hi.ne')

#print axioms supportProbe_rankOne
#print axioms supportProbe_sum_smul
#print axioms positive_summands_in_support
end ChenDokovic
