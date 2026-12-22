import EHZContactPlaneSubgradientRotation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! Source-only final gauge identification for the nonsmooth EHZ argument.
An exact linear Minty selection forces injectivity and hence an inverse in
finite dimension. The inverse shift is the real quadratic gauge matrix.
No square-root existence theorem or capacity law is asserted here. -/

noncomputable section
open scoped InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn
section GaugeIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real linear Minty selection for a nonnegative two-homogeneous energy is
injective. The support at a hypothetical nonzero null vector is tested along
its own line; no differentiability, lower Hessian bound, or spectral theorem
is needed. -/
theorem injective_of_linear_minty_selection
    (H : E → ℝ) (A : E →ₗ[ℝ] E)
    (hNonneg : ∀ v, 0 ≤ H v) (hZero : H 0 = 0)
    (hHom : ∀ (r : ℝ) v, H (r • v) = r ^ 2 * H v)
    (hGraph : ∀ x, Supports H (A x) (x - A x)) :
    Function.Injective A := by
  have hNull (z : E) (hz : A z = 0) : z = 0 := by
    by_contra hn
    have hsz : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (fun e => hn (norm_eq_zero.mp e))
    have hden : 0 < H z + 1 := by linarith [hNonneg z]
    let t : ℝ := ‖z‖ ^ 2 / (H z + 1)
    have ht : 0 < t := div_pos hsz hden
    have he : t * (H z + 1) = ‖z‖ ^ 2 := div_mul_cancel₀ _ hden.ne'
    have hA : Supports H (0 : E) z := by simpa [hz] using hGraph z
    have hp := hA (t • z)
    rw [hZero, sub_zero, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hHom] at hp
    have hh : t * ‖z‖ ^ 2 = t ^ 2 * H z + t ^ 2 := by rw [← he]; ring
    nlinarith only [hp, hh, sq_pos_of_ne_zero ht.ne']
  intro x y he
  apply sub_eq_zero.mp
  apply hNull
  rw [map_sub, he, sub_self]

/-- The Minty inverse shift represents the original squared Minkowski gauge
and is strictly positive as a quadratic form. This is the exact downstream
algebraic input for the symplectic positive-square-root step. -/
theorem gauge_eq_inverse_linear_minty_quadratic [FiniteDimensional ℝ E]
    (g : E → ℝ) (J : E →ₗ[ℝ] E) (A : E →ₗ[ℝ] E)
    (hNonneg : ∀ v, 0 ≤ g v) (hDef : ∀ v, g v = 0 → v = 0)
    (hHom : ∀ (r : ℝ) v, g (r • v) = |r| * g v)
    (hDual : SelfPolarGaugeWitness g J)
    (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ)
    (hGraph : ∀ x, Supports (gaugeEnergy g) (A x) (x - A x)) :
    ∃ e : E ≃ₗ[ℝ] E, (∀ x, e x = A x) ∧
      (∀ u, g u ^ 2 = ⟪e.symm u - u, u⟫_ℝ) ∧
      (∀ u, u ≠ 0 → 0 < ⟪e.symm u - u, u⟫_ℝ) ∧
      (∀ u v, ⟪e.symm u - u, v⟫_ℝ = ⟪e.symm v - v, u⟫_ℝ) := by
  have hg0 : g 0 = 0 := by simpa using hHom 0 (0 : E)
  have hH0 : gaugeEnergy g (0 : E) = 0 := by simp [gaugeEnergy, hg0]
  have hHn (x : E) : 0 ≤ gaugeEnergy g x := by unfold gaugeEnergy; positivity
  have hHh (r : ℝ) (x : E) : gaugeEnergy g (r • x) = r ^ 2 * gaugeEnergy g x := by
    unfold gaugeEnergy
    rw [hHom, mul_pow, sq_abs]
    ring
  have hi := injective_of_linear_minty_selection (gaugeEnergy g) A hHn hH0 hHh hGraph
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo A hi
  have he (x : E) : e x = A x := congrFun (LinearEquiv.coe_ofInjectiveEndo A hi) x
  have hInv (u : E) : A (e.symm u) = u := by rw [← he, e.apply_symm_apply]
  have hIso (u : E) : g u ^ 2 = ⟪e.symm u - u, u⟫_ℝ := by
    have hp := hGraph (e.symm u)
    rw [hInv] at hp
    exact ((supports_gaugeEnergy_iff_contact g J hNonneg hDef hHom hDual u _).1 hp).2.symm
  refine ⟨e, he, hIso, ?_, ?_⟩
  · intro u hu
    rw [← hIso]
    exact sq_pos_of_ne_zero (fun h => hu (hDef u h))
  · intro u v
    have hj : ⟪e.symm u, v⟫_ℝ = ⟪e.symm v, u⟫_ℝ := by
      calc
        ⟪e.symm u, v⟫_ℝ = ⟪A (e.symm v), e.symm u⟫_ℝ := by
          rw [hInv, real_inner_comm]
        _ = ⟪A (e.symm u), e.symm v⟫_ℝ := hSym _ _
        _ = ⟪e.symm v, u⟫_ℝ := by
          rw [hInv, real_inner_comm]
    rw [inner_sub_left, inner_sub_left, hj, real_inner_comm u v]

end GaugeIdentification
end EHZQuarterTurn

#print axioms EHZQuarterTurn.injective_of_linear_minty_selection
#print axioms EHZQuarterTurn.gauge_eq_inverse_linear_minty_quadratic
