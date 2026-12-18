import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

noncomputable section
namespace BGKEnergyOrbit

/-- The actual signed energy profile and electric field on a fixed velocity branch. -/
def distribution (G φ : ℝ → ℝ) (x v : ℝ) : ℝ := G (v^2/2-φ x)
def field (φd : ℝ → ℝ) (x : ℝ) : ℝ := -φd x

theorem characteristic_derivatives (G φ : ℝ → ℝ) (x v gx dx : ℝ)
    (hφ : HasDerivAt φ dx x) (hG : HasDerivAt G gx (v^2/2-φ x)) :
    HasDerivAt (fun y => distribution G φ y v) (-gx*dx) x ∧
    HasDerivAt (distribution G φ x) (gx*v) v ∧
    v*deriv (fun y => distribution G φ y v) x -
      field (fun _ => dx) x*deriv (distribution G φ x) v=0 := by
  have hx : HasDerivAt (fun y => distribution G φ y v) (-gx*dx) x := by
    have T := hG.comp x ((hasDerivAt_const x (v^2/2)).sub hφ)
    simpa [distribution, Function.comp_def, neg_mul, mul_neg] using T
  have hv : HasDerivAt (distribution G φ x) (gx*v) v := by
    have hd : HasDerivAt (fun w : ℝ => w^2/2-φ x) v v := by
      convert (((hasDerivAt_id v).pow 2).div_const 2).sub_const (φ x) using 1 <;> simp [id] <;> ring
    simpa [distribution, Function.comp_def] using hG.comp v hd
  refine ⟨hx,hv,?_⟩
  rw [hx.deriv,hv.deriv]
  unfold field
  ring

/-- The phase speed comes from the derivative of the true time map rather than an
independently chosen equation for the phase. -/
theorem energy_angle_derivatives (Ψ θ : ℝ → ℝ) (x a k j : ℝ) (hj : j ≠ 0)
    (hθ : HasDerivAt θ (k/j) x)
    (hΨ : HasDerivAt Ψ j (a*Real.cos (θ x))) :
    HasDerivAt (fun t => Ψ (a*Real.cos (θ t))) (-a*k*Real.sin (θ x)) x ∧
    HasDerivAt (fun t => -a*k*Real.sin (θ t)) (-(a*k^2*Real.cos (θ x))/j) x := by
  constructor
  · have T := hΨ.comp x ((Real.hasDerivAt_cos (θ x)).comp x hθ |>.const_mul a)
    convert T using 1
    field_simp
      <;> simp [id] <;> ring
  · have T := (Real.hasDerivAt_sin (θ x)).comp x hθ |>.const_mul (-a*k)
    convert T using 1
    ring
end BGKEnergyOrbit
