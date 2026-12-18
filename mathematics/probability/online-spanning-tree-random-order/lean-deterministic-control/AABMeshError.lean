import AABUniform
import Mathlib.Analysis.SpecialFunctions.Exponential
open Real
noncomputable section
namespace OnlineTreeControl

theorem discrete_error_bound (e : ℕ → ℝ) (A c : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (N : ℕ) (h0 : e 0 ≤ 0) (hs : ∀ j < N, e (j+1) ≤ (1+c)*e j+A) :
    ∀ j ≤ N, e j ≤ j*A*exp (c*j) := by
  intro j
  induction j with
  | zero => simpa using fun (_ : 0 ≤ N) => h0
  | succ j ih =>
    intro hj
    have hjN : j < N := by omega
    have hj' : e j ≤ (j:ℝ)*A*exp (c*j) := ih hjN.le
    have hc1 : 0 ≤ 1+c := by positivity
    have h := (hs j hjN).trans (add_le_add_right (mul_le_mul_of_nonneg_left hj' hc1) _)
    have hn : 0 ≤ (j:ℝ)*A*exp (c*j) := by positivity
    have h' := mul_le_mul_of_nonneg_right (add_one_le_exp c) hn
    rw [add_comm c 1] at h'
    have hexp : exp c * ((j:ℝ)*A*exp (c*j)) = (j:ℝ)*A*exp (c*(j+1)) := by
      rw [show c*((j:ℝ)+1)=c+c*j by ring, exp_add]
      ring
    rw [hexp] at h'
    have ha : A ≤ A*exp (c*((j:ℝ)+1)) := by
      simpa using mul_le_mul_of_nonneg_left (one_le_exp (by positivity : 0 ≤ c*((j:ℝ)+1))) hA
    rw [Nat.cast_succ]
    linarith only [h,h',ha, show ((j:ℝ)+1)*A*exp (c*((j:ℝ)+1)) =
      (j:ℝ)*A*exp (c*((j:ℝ)+1))+A*exp (c*((j:ℝ)+1)) by ring]

theorem mesh_error_terminal (e : ℕ → ℝ) (L E h : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hh : 0 ≤ h) (N : ℕ) (hN : 0 < N)
    (h0 : e 0 ≤ 0)
    (hs : ∀ j < N, e (j+1) ≤ (1+L*(h/N))*e j+E*(h/N)^2) :
    e N ≤ (E*h*exp (L*h))*(h/N) := by
  have hbound := discrete_error_bound e (E*(h/N)^2) (L*(h/N)) (by positivity)
    (by positivity) N h0 hs N le_rfl
  have hn : (N:ℝ) ≠ 0 := by positivity
  convert hbound using 1
  · have he : L*(h/(N:ℝ))*(N:ℝ) = L*h := by field_simp
    rw [he]
    field_simp [hn]
    <;> ring

#print axioms mesh_error_terminal
end OnlineTreeControl
