import SemidiskModel
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace SemidiskModel
open Set Filter
open scoped Topology ContDiff

def profile (k r : ℝ) := j1 (k*r)/r
def profileD (k r : ℝ) := k*j1p (k*r)/r-j1 (k*r)/r^2
def profileDD (k r : ℝ) := k^2*j1pp (k*r)/r - 2*k*j1p (k*r)/r^2 + 2*j1 (k*r)/r^3

theorem scaled_j1_deriv (k r : ℝ) :
    HasDerivAt (fun t => j1 (k*t)) (k*j1p (k*r)) r := by
  simpa only [id_eq,mul_one,one_mul,Function.comp_def,mul_comm k] using
    (j1_hasDeriv (k*r)).comp r ((hasDerivAt_id r).const_mul k)

theorem scaled_j1p_deriv (k r : ℝ) :
    HasDerivAt (fun t => j1p (k*t)) (k*j1pp (k*r)) r := by
  simpa only [id_eq,mul_one,one_mul,Function.comp_def,mul_comm k] using
    (j1p_hasDeriv (k*r)).comp r ((hasDerivAt_id r).const_mul k)

theorem profile_deriv (k : ℝ) {r : ℝ} (hr : r≠0) : HasDerivAt (profile k) (profileD k r) r := by
  convert ((scaled_j1_deriv k r).div (hasDerivAt_id r) hr) using 1
  unfold profileD
  simp only [id_eq,mul_one]
  field_simp
  <;> ring

theorem profileD_deriv (k : ℝ) {r : ℝ} (hr : r≠0) : HasDerivAt (profileD k) (profileDD k r) r := by
  convert (((scaled_j1p_deriv k r).const_mul k).div (hasDerivAt_id r) hr).sub
    ((scaled_j1_deriv k r).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr)) using 1
  unfold profileDD
  simp only [Pi.pow_apply,id_eq,mul_one,pow_one]
  field_simp
  <;> ring

theorem profile_ode (k : ℝ) {r : ℝ} (hr : r≠0) :
    profileDD k r + 3/r*profileD k r + k^2*profile k r = 0 := by
  have E := j1_ode (k*r)
  unfold profile profileD profileDD
  field_simp
  linear_combination E

def rPartialX (x y : ℝ) := x/radius (x,y)
def rPartialY (x y : ℝ) := y/radius (x,y)

theorem radius_hasDerivX {x y : ℝ} (h : 0<radius (x,y)) :
    HasDerivAt (fun t => radius (t,y)) (rPartialX x y) x := by
  have h0 : 0 < x^2+y^2 := by
    by_contra! H
    have E := Real.sqrt_eq_zero_of_nonpos H
    exact h.ne' E
  convert (((hasDerivAt_id x).pow 2).add_const (y^2)).sqrt h0.ne' using 1
  unfold rPartialX radius
  simp only [Pi.pow_apply,id_eq,pow_one, Nat.cast_ofNat, mul_one]
  have H : Real.sqrt (x^2+y^2) ≠ 0 := h.ne'
  field_simp
  <;> ring

theorem radius_hasDerivY {x y : ℝ} (h : 0<radius (x,y)) :
    HasDerivAt (fun t => radius (x,t)) (rPartialY x y) y := by
  have h0 : 0 < x^2+y^2 := by
    by_contra! H
    have E := Real.sqrt_eq_zero_of_nonpos H
    exact h.ne' E
  convert (((hasDerivAt_id y).pow 2).const_add (x^2)).sqrt h0.ne' using 1
  unfold rPartialY radius
  simp only [Pi.pow_apply,id_eq,pow_one, Nat.cast_ofNat, mul_one]
  have H : Real.sqrt (x^2+y^2) ≠ 0 := h.ne'
  field_simp
  <;> ring

/-- Extend the smooth formula as y times the regular radial factor. This is identically the
physical model, and it makes the interior differential identities independent of branches. -/
theorem mode_eq_y_profile (k x y : ℝ) : mode k (x,y) = y * profile k (radius (x,y)) := by
  unfold mode profile
  split
  · rw [‹radius (x,y)=0›,div_zero,mul_zero]
  · ring

def modeX (k x y : ℝ) := y * profileD k (radius (x,y)) * rPartialX x y
def modeY (k x y : ℝ) := profile k (radius (x,y)) + y*profileD k (radius (x,y))*rPartialY x y
def modeXX (k x y : ℝ) :=
  let r := radius (x,y)
  y*(profileDD k r*(x/r)^2 + profileD k r*(1/r-x^2/r^3))
def modeYY (k x y : ℝ) :=
  let r := radius (x,y)
  2*profileD k r*(y/r) + y*(profileDD k r*(y/r)^2 + profileD k r*(1/r-y^2/r^3))

theorem mode_hasDerivX (k : ℝ) {x y : ℝ} (h : 0<radius (x,y)) :
    HasDerivAt (fun t => mode k (t,y)) (modeX k x y) x := by
  simp_rw [mode_eq_y_profile]
  convert (((profile_deriv k h.ne').comp x (radius_hasDerivX h)).const_mul y) using 1
  unfold modeX
  ring

theorem mode_hasDerivY (k : ℝ) {x y : ℝ} (h : 0<radius (x,y)) :
    HasDerivAt (fun t => mode k (x,t)) (modeY k x y) y := by
  simp_rw [mode_eq_y_profile]
  convert (hasDerivAt_id y).mul ((profile_deriv k h.ne').comp y (radius_hasDerivY h)) using 1
  unfold modeY
  simp only [id_eq,one_mul, Function.comp_apply]
  ring

theorem modeX_hasDerivX (k : ℝ) {x y : ℝ} (h : 0<radius (x,y)) :
    HasDerivAt (fun t => modeX k t y) (modeXX k x y) x := by
  have H := (((profileD_deriv k h.ne').comp x (radius_hasDerivX h)).const_mul y).mul
    ((hasDerivAt_id x).div (radius_hasDerivX h) h.ne')
  convert H using 1
  unfold modeXX rPartialX
  simp only [Pi.div_apply,Pi.mul_apply,Function.comp_apply,id_eq,one_mul,mul_one]
  field_simp
  <;> ring

theorem modeY_hasDerivY (k : ℝ) {x y : ℝ} (h : 0<radius (x,y)) :
    HasDerivAt (fun t => modeY k x t) (modeYY k x y) y := by
  have H := ((profile_deriv k h.ne').comp y (radius_hasDerivY h)).add
    (((hasDerivAt_id y).mul ((profileD_deriv k h.ne').comp y (radius_hasDerivY h))).mul
      ((hasDerivAt_id y).div (radius_hasDerivY h) h.ne'))
  convert H using 1
  unfold modeYY rPartialY
  simp only [Pi.div_apply,Pi.mul_apply,Function.comp_apply,id_eq,one_mul,mul_one]
  field_simp
  <;> ring

theorem model_pointwise_helmholtz (k : ℝ) {x y : ℝ} (h : 0<radius (x,y)) :
    modeXX k x y + modeYY k x y = -k^2 * mode k (x,y) := by
  let r := radius (x,y)
  have r2 : r^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  rw [mode_eq_y_profile]
  unfold modeXX modeYY
  change y*(profileDD k r*(x/r)^2 + profileD k r*(1/r-x^2/r^3)) +
    (2*profileD k r*(y/r) + y*(profileDD k r*(y/r)^2 + profileD k r*(1/r-y^2/r^3))) =
      -k^2*(y*profile k r)
  have O := profile_ode k (r:=r) h.ne'
  have hr : r ≠ 0 := h.ne'
  field_simp [hr] at O ⊢
  linear_combination (y*r^2)*O + (y*profileD k r-y*profileDD k r*r)*r2

#print axioms model_pointwise_helmholtz
