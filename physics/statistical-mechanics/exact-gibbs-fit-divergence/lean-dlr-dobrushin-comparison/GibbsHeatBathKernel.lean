import GibbsHeatBath
open scoped BigOperators
open Function
namespace GibbsFit.Binary
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem agreesAway_iff_update (i : I) (x y : Word I) :
    agreesAway i x y ↔ Function.update x i (y i) = y := by
  refine ⟨agreesAway_update_eq, ?_⟩
  intro h
  rw [← h]
  exact agreesAway_update i x (y i)
theorem fiberMass_two_point (w : Word I → ℝ) (i : I) (x : Word I) :
    fiberMass w i x = w (Function.update x i false)+w (Function.update x i true) := by
  classical
  let x0 := Function.update x i false
  let x1 := Function.update x i true
  have hn : x0 ≠ x1 := by
    intro h
    have e := congrArg (fun x : Word I => x i) h
    simp [x0,x1] at e
  have h (y : Word I) : agreesAway i x y ↔ y=x0 ∨ y=x1 := by
    constructor
    · intro h
      have he := agreesAway_update_eq h
      cases hy : y i
      · left
        simpa [x0,hy] using he.symm
      · right
        simpa [x1,hy] using he.symm
    · rintro (rfl | rfl) <;> apply agreesAway_update
  unfold fiberMass
  calc
    _ = ∑ y, ((if y=x0 then w x0 else 0)+(if y=x1 then w x1 else 0)) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h0 : y=x0
      · subst y
        simp [h,hn]
      · by_cases h1 : y=x1
        · subst y
          simp [h,hn.symm]
        · simp [h,h0,h1]
    _ = _ := by simp [Finset.sum_add_distrib,x0,x1]
noncomputable def plusKernel (w : Word I → ℝ) (i : I) (x : Word I) : ℝ :=
  gibbsHeatBath w i x (Function.update x i true)
theorem plusKernel_formula (w : Word I → ℝ) (i : I) (x : Word I) :
    plusKernel w i x =
      w (Function.update x i true) /
      (w (Function.update x i false)+w (Function.update x i true)) := by
  unfold plusKernel gibbsHeatBath
  rw [if_pos (agreesAway_update i x true), fiberMass_two_point]
theorem actual_thermal_logistic_conditional {k : ℕ} (f : Block k→ℝ) (n : ℕ)
    (i : Fin (n+k+1)) (x : Word (Fin (n+k+1))) :
    plusKernel (thermalWeight f n) i x =
      (1 + Real.exp (cyclicEnergy f (Function.update x i true) -
                          cyclicEnergy f (Function.update x i false)))⁻¹ := by
  rw [plusKernel_formula]
  unfold thermalWeight
  let Z := ∑ v : Fin (n+k+1) → Bool, Real.exp (-cyclicEnergy f v)
  have hz : Z ≠ 0 := (cycZ_pos (cyclicEnergy f (n:=n))).ne'
  let E0 := cyclicEnergy f (Function.update x i false)
  let E1 := cyclicEnergy f (Function.update x i true)
  change (Real.exp (-E1)/Z)/(Real.exp (-E0)/Z+Real.exp (-E1)/Z) =
    (1 + Real.exp (E1-E0))⁻¹
  rw [← add_div,div_div_div_cancel_right₀ hz,Real.exp_sub]
  have h0 := Real.exp_pos (-E0)
  have h1 := Real.exp_pos (-E1)
  have h2 := Real.exp_pos E1
  have hsum : Real.exp (-E0)+Real.exp (-E1) ≠ 0 := by positivity
  rw [Real.exp_neg E0, Real.exp_neg E1]
  rw [← Real.exp_neg E0]
  have he : Real.exp E1 / Real.exp E0 = Real.exp E1 * Real.exp (-E0) := by
    rw [Real.exp_neg,div_eq_mul_inv]
  rw [he]
  field_simp
  <;> ring
#print axioms actual_thermal_logistic_conditional
end GibbsFit.Binary

