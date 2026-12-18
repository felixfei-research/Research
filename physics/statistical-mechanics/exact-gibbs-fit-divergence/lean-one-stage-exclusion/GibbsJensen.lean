import GibbsRare
import GibbsPeriodic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
noncomputable def rareEnergy (m : ℕ) (b : Block k) : ℝ := by
  classical
  exact if ∀ j : Fin m, ∀ hj : j.val < k+1, b ⟨j.val,hj⟩ = true
    then (m:ℝ)⁻¹ else 0

noncomputable def cycExpectation {N : ℕ} (E z : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ u, Real.exp (-E u)*z u) / ∑ u, Real.exp (-E u)

theorem cycZ_pos {N : ℕ} (E : (Fin N → Bool) → ℝ) :
    0 < ∑ u, Real.exp (-E u) := by
  classical
  let u₀ : Fin N → Bool := fun _ => false
  exact (Real.exp_pos (-E u₀)).trans_le (Finset.single_le_sum (f:=fun u => Real.exp (-E u))
    (fun u _ => (Real.exp_pos _).le) (Finset.mem_univ u₀))

theorem periodic_log_jensen {N : ℕ} (E z : (Fin N → Bool) → ℝ) (a : ℝ) :
    Real.log (∑ u, Real.exp (-E u)) - a * cycExpectation E z ≤
      Real.log (∑ u, Real.exp (-(E u + a*z u))) := by
  classical
  let Z : ℝ := ∑ u, Real.exp (-E u)
  have hZ : 0 < Z := cycZ_pos E
  let Z' : ℝ := ∑ u, Real.exp (-(E u + a*z u))
  have hZ' : 0 < Z' := cycZ_pos (fun u=>E u+a*z u)
  let p (u : Fin N → Bool) := Real.exp (-E u)/Z
  have hp (u : Fin N → Bool) : 0 ≤ p u := div_nonneg (Real.exp_pos _).le hZ.le
  have hp₁ : ∑ u, p u = 1 := by dsimp [p]; rw [← Finset.sum_div]; exact div_self hZ.ne'
  have hJ := convexOn_exp.map_sum_le (t:=Finset.univ) (w:=p) (p:=fun u => -a*z u)
    (fun u _ => hp u) hp₁ (fun u _ => mem_univ _)
  have hl : (∑ u, p u • (-a*z u)) = -a*cycExpectation E z := by
    unfold cycExpectation
    change (∑ u, Real.exp (-E u)/Z * (-a*z u)) = -a*((∑ u, Real.exp (-E u)*z u)/Z)
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hr : (∑ u, p u • Real.exp (-a*z u)) = Z'/Z := by
    dsimp only [Z', p, smul_eq_mul]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    rw [neg_add,Real.exp_add]
    ring
  rw [hl,hr] at hJ
  have h := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp,Real.log_div hZ'.ne' hZ.ne'] at h
  change Real.log Z - a*cycExpectation E z ≤ Real.log Z'
  linarith
end GibbsFit.Binary
