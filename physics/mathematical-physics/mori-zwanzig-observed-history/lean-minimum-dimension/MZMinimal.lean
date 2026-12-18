import MZMinimalLower
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul

open scoped BigOperators Matrix
open MeasureTheory Set
namespace MZMemory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Module.Finite ℂ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable abbrev ModeDim (R : J → Module.End ℂ E) (j : J) :=
  Module.finrank ℂ (LinearMap.range (R j))
noncomputable abbrev ModeStates (R : J → Module.End ℂ E) := Σ j, Fin (ModeDim R j)

noncomputable def modeBasis (R : J → Module.End ℂ E) (j : J) :=
  Module.finBasis ℂ (LinearMap.range (R j))

noncomputable def canonicalInput (R : J → Module.End ℂ E) : E →ₗ[ℂ] (ModeStates R → ℂ) where
  toFun x a := (modeBasis R a.1).equivFun ((R a.1).rangeRestrict x) a.2
  map_add' x y := by funext a; simp
  map_smul' k x := by funext a; simp

noncomputable def canonicalOutput (R : J → Module.End ℂ E) : (ModeStates R → ℂ) →ₗ[ℂ] E where
  toFun x := ∑ j, ((modeBasis R j).equivFun.symm (fun a => x ⟨j,a⟩) : LinearMap.range (R j))
  map_add' x y := by
    simp only [Pi.add_apply]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change ((((modeBasis R j).equivFun.symm ((fun a => x ⟨j,a⟩) + fun a => y ⟨j,a⟩)) : LinearMap.range (R j)) : E) = _
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' k x := by
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((((modeBasis R j).equivFun.symm (k • (fun a => x ⟨j,a⟩))) : LinearMap.range (R j)) : E) = _
    simp [add_smul, Finset.sum_add_distrib]

noncomputable def canonicalGenerator (R : J → Module.End ℂ E) (freq : J → ℝ) :
    Matrix (ModeStates R) (ModeStates R) ℂ :=
  Matrix.diagonal (fun a => (freq a.1 : ℂ)*Complex.I)

noncomputable def hiddenExp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Module.End ℂ (ι → ℂ) :=
  (NormedSpace.exp ℂ ((t:ℂ) • A)).mulVecLin

theorem hiddenExp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (t s : ℝ) : hiddenExp A (t+s) = (hiddenExp A t).comp (hiddenExp A s) := by
  have hc : Commute ((t:ℂ) • A) ((s:ℂ) • A) := by
    change ((t:ℂ) • A)*((s:ℂ) • A)=((s:ℂ) • A)*((t:ℂ) • A)
    simp [smul_smul,mul_comm t s]
  rw [hiddenExp,hiddenExp,hiddenExp,Complex.ofReal_add,add_smul,Matrix.exp_add_of_commute ℂ _ _ hc]
  exact Matrix.mulVecLin_mul _ _

theorem canonicalExp (R : J → Module.End ℂ E) (freq : J → ℝ) (t : ℝ) :
    hiddenExp (canonicalGenerator R freq) t =
      (Matrix.diagonal (fun a : ModeStates R => phase (freq a.1) t)).mulVecLin := by
  unfold hiddenExp canonicalGenerator
  rw [← Matrix.diagonal_smul,Matrix.exp_diagonal]
  apply congrArg (fun v : ModeStates R → ℂ => (Matrix.diagonal v).mulVecLin)
  funext a
  rw [Pi.coe_exp,←Complex.exp_eq_exp_ℂ]
  congr 1
  simp [phase,Complex.ofReal_mul]
  ring

theorem exact_upper (R : J → Module.End ℂ E) (freq : J → ℝ) (t : ℝ) (x : E) :
    canonicalOutput R (hiddenExp (canonicalGenerator R freq) t (canonicalInput R x)) =
      ∑ j, phase (freq j) t • R j x := by
  rw [canonicalExp]
  unfold canonicalOutput
  change (∑ j, (((modeBasis R j).equivFun.symm
      (fun a => ((Matrix.diagonal (fun b : ModeStates R => phase (freq b.1) t)).mulVecLin
        (canonicalInput R x)) ⟨j,a⟩)) : LinearMap.range (R j)) : E) = _
  apply Finset.sum_congr rfl
  intro j _
  have h : (fun a => ((Matrix.diagonal (fun b : ModeStates R => phase (freq b.1) t)).mulVecLin
        (canonicalInput R x)) ⟨j,a⟩) =
      phase (freq j) t • (modeBasis R j).equivFun ((R j).rangeRestrict x) := by
    funext a
    simp [Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,canonicalInput,Pi.smul_apply,smul_eq_mul]
  rw [h,map_smul,LinearEquiv.symm_apply_apply]
  rfl

/-- Exact minimal complex dimension of the finite LTI auxiliary state
realizing the prescribed persistent memory modes modulo an L¹ kernel. -/
theorem minimal_auxiliary_states (R : J → Module.End ℂ E) (freq : J → ℝ)
    (hinj : Function.Injective freq) :
    (Fintype.card (ModeStates R) = ∑ j, Module.finrank ℂ (LinearMap.range (R j))) ∧
    (∀ t x, canonicalOutput R (hiddenExp (canonicalGenerator R freq) t (canonicalInput R x)) =
      ∑ j, phase (freq j) t • R j x) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
      (B : (ι → ℂ) →ₗ[ℂ] E) (C : E →ₗ[ℂ] (ι → ℂ)),
      (∀ x, TailL1 (fun t => B (hiddenExp A t (C x)) - ∑ j, phase (freq j) t • R j x)) →
      (∑ j, Module.finrank ℂ (LinearMap.range (R j))) ≤ Fintype.card ι) := by
  refine ⟨by simp [Fintype.card_sigma],exact_upper R freq,?_⟩
  intro ι _ _ A B C h
  simpa only [Module.finrank_fintype_fun_eq_card] using
    hidden_dimension_lower (hiddenExp A) (hiddenExp_add A) B C freq hinj R h

#print axioms minimal_auxiliary_states
end MZMemory
