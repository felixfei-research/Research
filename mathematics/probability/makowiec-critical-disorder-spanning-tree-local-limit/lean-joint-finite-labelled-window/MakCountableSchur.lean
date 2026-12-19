import MakLaplacianStep
import Mathlib.Analysis.InnerProductSpace.l2Space

open Finset
namespace MakWindow
variable {V : Type*}

/-- Local finite rows, countably many vertices: the symmetric lazy Laplacian
Schur estimate is in actual `ℓ²`, not merely a finite-dimensional norm. -/
theorem local_schur_sq (w : V → V → ℝ) (row : V → Finset V) (D : ℝ)
    (hD : 0 ≤ D) (hw : ∀ i j, 0 ≤ w i j)
    (hSupport : ∀ i j, j ∉ row i → w i j = 0)
    (hRows : ∀ i, ∑ j ∈ row i, w i j ≤ D)
    (hCols : ∀ j (s : Finset V), ∑ i ∈ s, w i j ≤ D)
    (f : V → ℝ) (hf : Summable (fun j => f j ^ 2)) :
    (Summable fun i => (∑ j ∈ row i, w i j * f j)^2) ∧
      ∑' i, (∑ j ∈ row i, w i j * f j)^2 ≤ D^2 * ∑' j, (f j)^2 := by
  classical
  have hfin (s : Finset V) :
      ∑ i ∈ s, (∑ j ∈ row i, w i j * f j)^2 ≤ D^2 * ∑' j, (f j)^2 := by
    let t := s.biUnion row
    have hsub : ∀ i ∈ s, row i ⊆ t := fun i hi j hj =>
      mem_biUnion.mpr ⟨i,hi,hj⟩
    have heq (i) (hi : i ∈ s) :
        ∑ j ∈ row i, w i j * (f j)^2 = ∑ j ∈ t, w i j * (f j)^2 :=
      sum_subset (hsub i hi) (fun j _ hj => by simp [hSupport i j hj])
    calc
      _ ≤ ∑ i ∈ s, D * (∑ j ∈ row i, w i j * (f j)^2) := by
        apply sum_le_sum
        intro i _
        have hc := sum_sq_le_sum_mul_sum_of_sq_eq_mul (row i)
          (r := fun j => w i j * f j) (f := w i) (g := fun j => w i j * (f j)^2)
          (fun j _ => hw i j) (fun j _ => mul_nonneg (hw i j) (sq_nonneg _))
          (fun j _ => by ring)
        exact hc.trans (mul_le_mul_of_nonneg_right (hRows i)
          (sum_nonneg (fun j _ => mul_nonneg (hw i j) (sq_nonneg _))))
      _ = D * (∑ j ∈ t, (∑ i ∈ s, w i j) * (f j)^2) := by
        rw [← mul_sum]
        congr 1
        calc
          _ = ∑ i ∈ s, ∑ j ∈ t, w i j * (f j)^2 := sum_congr rfl heq
          _ = _ := by rw [sum_comm]; simp_rw [sum_mul]
      _ ≤ D * (∑ j ∈ t, D * (f j)^2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hCols j s) (sq_nonneg _)) hD
      _ ≤ _ := by
        rw [← mul_sum, ← mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_left
          (hf.sum_le_tsum t (fun i _ => sq_nonneg _)) (sq_nonneg _)
  have hsum := summable_of_sum_le (f := fun i => (∑ j ∈ row i, w i j * f j)^2)
    (fun i => sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
end MakWindow
