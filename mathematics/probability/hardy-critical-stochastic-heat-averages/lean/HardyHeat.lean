import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace HardyHeat
noncomputable def weight (a r : ℝ) := Real.exp (Real.log r * (-a))
noncomputable def slope (a r : ℝ) := weight a r * (-a / r)
theorem weight_derivatives (a r : ℝ) (hr : 0 < r) :
    weight a r = r ^ (-a) ∧ HasDerivAt (weight a) (slope a r) r ∧
    HasDerivAt (slope a) (weight a r*a*(a+1)/r^2) r := by
  have h : HasDerivAt (weight a) (slope a r) r := by
    change HasDerivAt (fun x => Real.exp (Real.log x * (-a))) (slope a r) r
    simpa [weight, slope, div_eq_mul_inv, mul_comm r⁻¹ (-a)] using
      ((Real.hasDerivAt_log hr.ne').mul_const (-a)).exp
  refine ⟨(Real.rpow_def_of_pos hr (-a)).symm,h,?_⟩
  unfold slope
  convert h.mul ((hasDerivAt_inv hr.ne').const_mul (-a)) using 1
  simp [slope,div_eq_mul_inv]
  field_simp [hr.ne']
theorem radial_conjugation (d r : ℝ) (hr : 0 < r) (f fp : ℝ → ℝ) (b : ℝ)
    (hf : HasDerivAt f (fp r) r) (hfp : HasDerivAt fp b r) :
    let a := (d-2)/2
    let u := fun x => weight a x*f x
    let up := fun x => slope a x*f x+weight a x*fp x
    let upp := weight a r*a*(a+1)/r^2*f r+2*slope a r*fp r+weight a r*b
    HasDerivAt u (up r) r ∧ HasDerivAt up upp r ∧
      upp+(d-1)/r*up r+a^2/r^2*u r = weight a r*(b+fp r/r) := by
  dsimp
  let a := (d-2)/2
  obtain ⟨_,hh,hh'⟩ := weight_derivatives a r hr
  change HasDerivAt (fun x => weight a x*f x) _ r ∧ _
  refine ⟨hh.mul hf,?_,?_⟩
  · convert (hh'.mul hf).add (hh.mul hfp) using 1
    ring
  · simp only [slope]
    field_simp
    ring
theorem radial_ground_state (d r : ℝ) (hr : 0 < r) :
    let a := (d-2)/2
    weight a r*a*(a+1)/r^2+(d-1)/r*slope a r+a^2/r^2*weight a r=0 := by
  dsimp [slope]
  field_simp
  ring
end HardyHeat
#print axioms HardyHeat.weight_derivatives
#print axioms HardyHeat.radial_conjugation
#print axioms HardyHeat.radial_ground_state
