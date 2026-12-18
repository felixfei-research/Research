import BosePairBound
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open scoped BigOperators Matrix
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hilbert_trace_jensen (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (d : ι → ℝ)
    (hForm : ∀ x : ι → ℝ, (∑ j, d j*(x j)^2) ≤ x ⬝ᵥ (H *ᵥ x))
    (β : ℝ) (hβ : 0 ≤ β) :
    (∑ i, Real.exp (-β * hH.eigenvalues i)) ≤ ∑ j, Real.exp (-β*d j) := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have h₁ : star U*U = 1 := unitary.coe_star_mul_self _
  have h₂ : U*star U = 1 := unitary.coe_mul_star_self _
  have hc (i : ι) : ∑ j, U j i ^ 2 = 1 := by
    have e := congrArg (fun A : Matrix ι ι ℝ => A i i) h₁
    simpa [Matrix.mul_apply,Matrix.star_apply,pow_two,U] using e
  have hr (j : ι) : ∑ i, U j i ^ 2 = 1 := by
    have e := congrArg (fun A : Matrix ι ι ℝ => A j j) h₂
    simpa [Matrix.mul_apply,Matrix.star_apply,pow_two,U] using e
  have hEig (i : ι) : H *ᵥ (fun j => U j i) = fun j => hH.eigenvalues i * U j i := by
    have e := hH.mulVec_eigenvectorBasis i
    funext j
    exact congrFun e j
  have hStep (i : ι) : Real.exp (-β*hH.eigenvalues i) ≤
      ∑ j, (U j i)^2*Real.exp (-β*d j) := by
    have hF := hForm (fun j => U j i)
    rw [hEig, dotProduct] at hF
    have e : (∑ j, U j i*(hH.eigenvalues i*U j i)) = hH.eigenvalues i := by
      have he : (fun j => U j i*(hH.eigenvalues i*U j i)) =
          fun j => hH.eigenvalues i*(U j i)^2 := by ext j; ring
      simp [he,←Finset.mul_sum,hc]
    rw [e] at hF
    have hdiv : -β*hH.eigenvalues i ≤ ∑ j, (U j i)^2 * (-β*d j) := by
      have h := mul_le_mul_of_nonpos_left hF (neg_nonpos.mpr hβ)
      rw [Finset.mul_sum] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact (Real.exp_le_exp.mpr hdiv).trans
      (convexOn_exp.map_sum_le (fun j _ => sq_nonneg _) (hc i) (fun _ _ => Set.mem_univ _))
  calc
    _ ≤ ∑ i, ∑ j, (U j i)^2*Real.exp (-β*d j) := Finset.sum_le_sum fun i _ => hStep i
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,hr,one_mul]

end BoseTransfer
