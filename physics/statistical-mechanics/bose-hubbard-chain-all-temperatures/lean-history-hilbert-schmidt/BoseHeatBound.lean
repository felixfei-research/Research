import BoseDysonPositive
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_trace_exp (A : Mat ι) (h : A.IsHermitian) (t : ℝ) :
    (matExp A t).trace = ∑ i, Real.exp (t*h.eigenvalues i) := by
  let U : Mat ι := h.eigenvectorUnitary
  have hU : IsUnit U := ⟨unitary.toUnits h.eigenvectorUnitary,rfl⟩
  have hS : U⁻¹ = star U := Matrix.inv_eq_right_inv (unitary.coe_mul_star_self h.eigenvectorUnitary)
  have h₁ : star U*U=1 := unitary.coe_star_mul_self h.eigenvectorUnitary
  let D := Matrix.diagonal h.eigenvalues
  have hA : A=U*D*star U := by simpa [U,D] using h.spectral_theorem
  have hs : t • A = U * (t • D) * U⁻¹ := by
    rw [hS,mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun x : Mat ι => t • x) hA
  unfold matExp
  rw [hs,Matrix.exp_conj ℝ U _ hU,hS,Matrix.trace_mul_comm,←Matrix.mul_assoc,h₁,one_mul]
  have eq : t • D = Matrix.diagonal (fun i => t*h.eigenvalues i) := by
    exact (Matrix.diagonal_smul t h.eigenvalues).symm
  rw [eq,Matrix.exp_diagonal,Matrix.trace_diagonal]
  simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]

def weightC (U μ J : ℝ) := ((U/2+|μ|+2*J)^2)/U+2*J

theorem onsite_linear_lower {U μ J : ℝ} (hU : 0 < U) (hJ : 0 ≤ J) (n : ℕ) :
    U/4*(n:ℝ) - weightC U μ J ≤ site U μ n - 2*J*((n:ℝ)+1) := by
  let c : ℝ := U/2+|μ|+2*J
  have ha : (0:ℝ) ≤ n := by positivity
  have hq : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by
    cases n with
    | zero => simp
    | succ n => simpa [pow_two] using (Nat.le_mul_of_pos_right (n+1) (by omega)))
  have hc : μ ≤ |μ| := le_abs_self μ
  have he : 0 ≤ U/4*((n:ℝ)-2*c/U)^2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ U/4 by positivity)
  have hoff := mul_le_mul_of_nonneg_right hc ha
  have hsq :
      U/4*((n:ℝ)-2*c/U)^2 = U/4*(n:ℝ)^2-c*n+c^2/U := by field_simp; ring
  rw [hsq] at he
  unfold site weightC
  dsimp [c] at he
  nlinarith

theorem one_site_geometric_bound (Q : ℕ) {β U : ℝ} (hβ : 0 < β) (hU : 0 < U) :
    (∑ p : Fin (Q+1), Real.exp (-β* (U/4) * p.val)) ≤
      (1-Real.exp (-β*(U/4)))⁻¹ := by
  let r := Real.exp (-β*(U/4))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (by positivity))
  have he (p : Fin (Q+1)) : Real.exp (-β*(U/4)*p.val) = r^p.val := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun n _ => pow_nonneg hr0 _)

theorem doubled_heat_trace_uniform {β U μ J : ℝ} (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J)
    (Q₁ Q₂ : ℕ) :
    (matExp (doubledH Q₁ Q₂ U μ J) (-β)).trace ≤
      Real.exp (2*β*weightC U μ J) * ((1-Real.exp (-β*(U/4)))⁻¹)^2 := by
  let d (p : PairConfig Q₁ Q₂) := U/4*((p.1.val:ℝ)+p.2.val)-2*weightC U μ J
  have hd (v : PairConfig Q₁ Q₂ → ℝ) :
      (∑ p, d p*(v p)^2) ≤ v ⬝ᵥ (doubledH Q₁ Q₂ U μ J *ᵥ v) := by
    rw [pairing_matrix_form]
    refine le_trans (Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      (pair_form_bound U μ J hJ v)
    have h₁ := onsite_linear_lower (μ:=μ) hU hJ p.1.val
    have h₂ := onsite_linear_lower (μ:=μ) hU hJ p.2.val
    dsimp [d]
    linarith
  rw [hermitian_trace_exp _ (doubled_isHermitian _ _ _ _ _) _]
  refine (hilbert_trace_jensen _ (doubled_isHermitian _ _ _ _ _) _ hd β hβ.le).trans ?_
  have E (p : PairConfig Q₁ Q₂) : Real.exp (-β*d p) =
      Real.exp (2*β*weightC U μ J) *
        (Real.exp (-β*(U/4)*p.1.val)*Real.exp (-β*(U/4)*p.2.val)) := by
    rw [←Real.exp_add,←Real.exp_add]
    dsimp [d]
    ring_nf
  simp_rw [E]
  rw [←Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (one_site_geometric_bound Q₁ hβ hU) (one_site_geometric_bound Q₂ hβ hU)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (inv_nonneg.mpr (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (by positivity)))))) (Real.exp_pos _).le

end BoseTransfer
