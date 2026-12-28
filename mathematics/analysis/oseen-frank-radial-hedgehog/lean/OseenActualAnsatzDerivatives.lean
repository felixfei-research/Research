import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real
noncomputable section
namespace OseenRecovery

def radialAmp (B : ℝ) := Real.sqrt (1-B^2)
def radialComp (B α : ℝ) := radialAmp B * Real.cos α
def azimuthComp (B α : ℝ) := radialAmp B * Real.sin α

theorem radialAmp_pos (B : ℝ) (hB : |B| < 1) :
    0 < radialAmp B := by
  apply Real.sqrt_pos.2
  have hs : B^2 < (1:ℝ)^2 := sq_lt_sq.mpr (by simpa using hB)
  linarith

theorem radialAmp_sq (B : ℝ) (hB : |B| < 1) :
    radialAmp B ^ 2 = 1 - B^2 := by
  apply Real.sq_sqrt
  have hs : B^2 < (1:ℝ)^2 := sq_lt_sq.mpr (by simpa using hB)
  linarith

theorem ansatz_unit (B α : ℝ) (hB : |B| < 1) :
    radialComp B α ^ 2 + B^2 + azimuthComp B α ^ 2 = 1 := by
  unfold radialComp azimuthComp
  calc
    _ = radialAmp B^2 * (Real.sin α^2 + Real.cos α^2) + B^2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, radialAmp_sq B hB]; ring

theorem radialAmp_derivative {B : ℝ → ℝ} {x B' : ℝ}
    (hB : HasDerivAt B B' x) (hb : |B x| < 1) :
    HasDerivAt (fun y => radialAmp (B y)) (-B x * B' / radialAmp (B x)) x := by
  have hp : 0 < 1 - B x ^ 2 := by
    have hs : B x ^ 2 < (1:ℝ)^2 := sq_lt_sq.mpr (by simpa using hb)
    linarith
  have h := ((hasDerivAt_const x (1:ℝ)).sub (hB.pow 2)).sqrt hp.ne'
  convert h using 1
  unfold radialAmp
  simp
  ring

theorem ansatz_derivatives {B α : ℝ → ℝ} {x B' α' : ℝ}
    (hB : HasDerivAt B B' x) (hα : HasDerivAt α α' x) (hb : |B x| < 1) :
    HasDerivAt (fun y => radialComp (B y) (α y))
      ((-B x * B' / radialAmp (B x)) * Real.cos (α x) -
        radialAmp (B x) * Real.sin (α x) * α') x ∧
    HasDerivAt (fun y => azimuthComp (B y) (α y))
      ((-B x * B' / radialAmp (B x)) * Real.sin (α x) +
        radialAmp (B x) * Real.cos (α x) * α') x := by
  have hR := radialAmp_derivative hB hb
  constructor
  · convert hR.mul hα.cos using 1 <;> ring
  · convert hR.mul hα.sin using 1 <;> ring

theorem polarProfileDerivative {h : ℝ → ℝ} {θ hp a b N θ0 : ℝ}
    (hh : HasDerivAt h hp θ) (hN : N ≠ 0) :
    HasDerivAt (fun x => h x * a * Real.cos (N*(x-θ0)))
      (hp*a*Real.cos (N*(θ-θ0)) - N*h θ*a*Real.sin (N*(θ-θ0))) θ ∧
    HasDerivAt (fun x => h x ^ 2 * b * Real.sin (2*N*(x-θ0))/N)
      (2*h θ^2*b*Real.cos (2*N*(θ-θ0)) +
        2*h θ*hp*b*Real.sin (2*N*(θ-θ0))/N) θ := by
  have hphase : HasDerivAt (fun x : ℝ => N*(x-θ0)) N θ := by
    convert (hasDerivAt_const θ N).mul ((hasDerivAt_id θ).sub_const θ0) using 1
    simp
  have hphase2 : HasDerivAt (fun x : ℝ => 2*N*(x-θ0)) (2*N) θ := by
    convert (hasDerivAt_const θ (2*N)).mul ((hasDerivAt_id θ).sub_const θ0) using 1
    simp
  constructor
  · convert (hh.mul_const a).mul hphase.cos using 1 <;> ring
  · convert (((hh.pow 2).mul_const b).mul hphase2.sin).div_const N using 1
    simp
    field_simp [hN]
    <;> ring

theorem temporalProfileDerivative {a b : ℝ → ℝ} {t ap bp h N ξ : ℝ}
    (ha : HasDerivAt a ap t) (hb : HasDerivAt b bp t) :
    HasDerivAt (fun x => h*a x*Real.cos ξ) (h*ap*Real.cos ξ) t ∧
    HasDerivAt (fun x => h^2*b x*Real.sin (2*ξ)/N) (h^2*bp*Real.sin (2*ξ)/N) t := by
  constructor
  · exact (ha.const_mul h).mul_const _
  · exact ((hb.const_mul (h^2)).mul_const _).div_const _

#print axioms ansatz_unit
#print axioms ansatz_derivatives
#print axioms polarProfileDerivative
#print axioms temporalProfileDerivative
end OseenRecovery
