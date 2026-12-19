import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology Matrix
namespace OverhauserActual

def R (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

def block (n₁ n₂ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  R θ * Matrix.diagonal ![n₁,n₂] * (R θ)ᵀ

lemma rotation_orthogonal (θ : ℝ) : (R θ)ᵀ*R θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.one_apply]
  all_goals nlinarith [Real.sin_sq_add_cos_sq θ]

lemma block_entries (n₁ n₂ θ : ℝ) :
    block n₁ n₂ θ =
      !![n₁ + (n₂-n₁)*Real.sin θ^2, (n₁-n₂)*Real.sin θ*Real.cos θ;
        (n₁-n₂)*Real.sin θ*Real.cos θ, n₂ + (n₁-n₂)*Real.sin θ^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,R,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.diagonal_apply]
  all_goals nlinarith [congrArg (fun a : ℝ => a*n₁) (Real.sin_sq_add_cos_sq θ),congrArg (fun a : ℝ => a*n₂) (Real.sin_sq_add_cos_sq θ)]

def fockCost (n₁ n₂ e₁ e₂ θ : ℝ) :=
  e₁*((block n₁ n₂ θ) 0 0-n₁)+e₂*((block n₁ n₂ θ) 1 1-n₂)

theorem fockCost_exact (n₁ n₂ e₁ e₂ θ : ℝ) :
    fockCost n₁ n₂ e₁ e₂ θ = (n₁-n₂)*(e₂-e₁)*Real.sin θ^2 := by
  simp only [fockCost,block_entries]
  simp
  ring

lemma tendsto_sin_scaled (a : ℝ) :
    Tendsto (fun t : ℝ => Real.sin (t*a)/t) (𝓝[≠] 0) (𝓝 a) := by
  have h := (Real.hasDerivAt_sin ((0:ℝ)*a)).comp 0 ((hasDerivAt_id (0:ℝ)).mul_const a)
  have h0 : HasDerivAt (fun t : ℝ => Real.sin (t*a)) a 0 := by simpa using h
  simpa [div_eq_mul_inv,mul_comm] using h0.tendsto_slope_zero

theorem tangent_block_offdiagonal (n₁ n₂ a : ℝ) :
    Tendsto (fun t : ℝ => (block n₁ n₂ (t*a)) 0 1/t) (𝓝[≠] 0) (𝓝 ((n₁-n₂)*a)) := by
  have h := (tendsto_sin_scaled a).mul
    (show Tendsto (fun t : ℝ => Real.cos (t*a)) (𝓝[≠] 0) (𝓝 1) by
      have hc : ContinuousWithinAt (fun t : ℝ => Real.cos (t*a)) ({0}ᶜ : Set ℝ) 0 :=
        Continuous.continuousAt (by fun_prop) |>.continuousWithinAt
      simpa [ContinuousWithinAt] using hc)
  have hh := (tendsto_const_nhds (x:=n₁-n₂)).mul h
  simp only [mul_one] at hh
  apply hh.congr
  intro t
  simp [block_entries]
  ring

end OverhauserActual

namespace OverhauserActual
theorem tangent_block_diagonal (n₁ n₂ a : ℝ) :
    Tendsto (fun t : ℝ => ((block n₁ n₂ (t*a)) 0 0-n₁)/t^2)
      (𝓝[≠] 0) (𝓝 ((n₂-n₁)*a^2)) := by
  apply (((tendsto_sin_scaled a).pow 2).const_mul (n₂-n₁)).congr
  intro t
  simp [block_entries,div_pow]
  ring

theorem tangent_fock_cost (n₁ n₂ e₁ e₂ a : ℝ) :
    Tendsto (fun t : ℝ => fockCost n₁ n₂ e₁ e₂ (t*a)/t^2)
      (𝓝[≠] 0) (𝓝 ((n₁-n₂)*(e₂-e₁)*a^2)) := by
  apply (((tendsto_sin_scaled a).pow 2).const_mul ((n₁-n₂)*(e₂-e₁))).congr
  intro t
  simp [fockCost_exact,div_pow]
  ring

def diagShift (n₁ n₂ a t : ℝ) := (block n₁ n₂ (t*a)) 0 0-n₁

lemma diag_shift_linear_zero (n₁ n₂ a : ℝ) :
    Tendsto (fun t : ℝ => diagShift n₁ n₂ a t/t) (𝓝[≠] 0) (𝓝 0) := by
  have hsin : Tendsto (fun t : ℝ => Real.sin (t*a)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun t : ℝ => Real.sin (t*a)) ({0}ᶜ : Set ℝ) 0 :=
      Continuous.continuousAt (by fun_prop) |>.continuousWithinAt
    simpa [ContinuousWithinAt] using hc
  have hh := ((tendsto_sin_scaled a).mul hsin).const_mul (n₂-n₁)
  simp only [mul_zero] at hh
  apply hh.congr
  intro t
  simp [diagShift,block_entries]
  ring
end OverhauserActual
