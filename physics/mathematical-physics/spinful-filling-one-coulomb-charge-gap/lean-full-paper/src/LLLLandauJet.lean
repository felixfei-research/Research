import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace LLLCharge
noncomputable section
open Complex

def magneticY (x : ℝ) (f dy : ℂ) := dy + I * (x : ℂ) * f
def landauFirst (x : ℝ) (f dx dy : ℂ) := dx - I * magneticY x f dy

def magneticCurrentDerivative (x : ℝ) (f dx dy dxy dyx : ℂ) : ℝ :=
  (star dx * magneticY x f dy +
      star f * (dxy + I*f + I*(x:ℂ)*dx) -
      star dy * dx - star f * dyx).im

/-- Pointwise magnetic completion of the square, with the current-curl term
retained exactly. The equality of mixed spatial jets is the only premise. -/
theorem landau_square_jet (x : ℝ) (f dx dy dxy dyx : ℂ) (h : dxy = dyx) :
    ‖landauFirst x f dx dy‖^2 =
      ‖dx‖^2 + ‖magneticY x f dy‖^2 - ‖f‖^2 +
        magneticCurrentDerivative x f dx dy dxy dyx := by
  subst dyx
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp [landauFirst, magneticY, magneticCurrentDerivative, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

#print axioms landau_square_jet
end
end LLLCharge
