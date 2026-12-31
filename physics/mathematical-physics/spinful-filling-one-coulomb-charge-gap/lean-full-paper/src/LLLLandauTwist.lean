import LLLLandauCurrent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
namespace LLLCharge
noncomputable section
open Complex

def landauPhase (L y : ℝ) : ℂ := Complex.exp (-I*(L:ℂ)*(y:ℂ))
def landauTwisted (L : ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  (∀ x y, f (x+L,y) = landauPhase L y * f (x,y)) ∧
    (∀ x y, f (x,y+L) = f (x,y))

theorem landau_phase_derivative (L y : ℝ) :
    HasDerivAt (landauPhase L) ((-I*(L:ℂ))*landauPhase L y) y := by
  have h := ((hasDerivAt_id y).ofReal_comp.const_mul (-I*(L:ℂ))).cexp
  convert h using 1
  simp [landauPhase]
  ring

theorem landau_phase_unit (L y : ℝ) : star (landauPhase L y)*landauPhase L y=1 := by
  rw [← starRingEnd_apply]
  unfold landauPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have H : (starRingEnd ℂ) (-I*(L:ℂ)*(y:ℂ)) + -I*(L:ℂ)*(y:ℂ) = 0 := by
    simp
  rw [H, Complex.exp_zero]

theorem landau_Dx_twist {f : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : Differentiable ℝ f) (ht : landauTwisted L f) (x y : ℝ) :
    landauDx f (x+L,y) = landauPhase L y * landauDx f (x,y) := by
  have A := (landau_partial_x (hf (x+L,y))).comp_add_const x L
  have B := (landau_partial_x (hf (x,y))).const_mul (landauPhase L y)
  have E : (fun t : ℝ => f (t+L,y)) = fun t => landauPhase L y * f (t,y) :=
    funext (fun t => ht.1 t y)
  rw [E] at A
  exact A.unique B

theorem landau_Dy_twist {f : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : Differentiable ℝ f) (ht : landauTwisted L f) (x y : ℝ) :
    landauDy f (x+L,y) = (-I*(L:ℂ))*landauPhase L y*f (x,y) +
      landauPhase L y*landauDy f (x,y) := by
  have A := landau_partial_y (hf (x+L,y))
  have B := (landau_phase_derivative L y).mul (landau_partial_y (hf (x,y)))
  have E : (fun t : ℝ => f (x+L,t)) = fun t => landauPhase L t*f (x,t) :=
    funext (fun t => ht.1 x t)
  rw [E] at A
  exact A.unique B

theorem landau_magneticY_twist {f : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : Differentiable ℝ f) (ht : landauTwisted L f) (x y : ℝ) :
    magneticY (x+L) (f (x+L,y)) (landauDy f (x+L,y)) =
      landauPhase L y * magneticY x (f (x,y)) (landauDy f (x,y)) := by
  rw [ht.1 x y,landau_Dy_twist hf ht]
  simp [magneticY]
  ring

theorem landau_Dx_period {f : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : Differentiable ℝ f) (ht : landauTwisted L f) (x y : ℝ) :
    landauDx f (x,y+L) = landauDx f (x,y) := by
  have A := landau_partial_x (hf (x,y+L))
  have B := landau_partial_x (hf (x,y))
  have E : (fun t : ℝ => f (t,y+L)) = fun t => f (t,y) :=
    funext (fun t => ht.2 t y)
  rw [E] at A
  exact A.unique B

theorem landau_current_boundary_x {f : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : Differentiable ℝ f) (ht : landauTwisted L f) (y : ℝ) :
    landauJx f (L,y) = landauJx f (0,y) := by
  have E := landau_magneticY_twist hf ht 0 y
  have F := ht.1 0 y
  simp only [zero_add] at E F
  unfold landauJx
  rw [E,F,star_mul]
  rw [mul_assoc,← mul_assoc (star (landauPhase L y)),landau_phase_unit,one_mul]

theorem landau_current_boundary_y {f : ℝ × ℝ → ℂ} {L : ℝ}
    (hf : Differentiable ℝ f) (ht : landauTwisted L f) (x : ℝ) :
    landauJy f (x,L) = landauJy f (x,0) := by
  have E := landau_Dx_period hf ht x 0
  have F := ht.2 x 0
  simp only [zero_add] at E F
  unfold landauJy
  rw [E,F]

#print axioms landau_magneticY_twist
#print axioms landau_current_boundary_x
#print axioms landau_current_boundary_y
end
end LLLCharge
