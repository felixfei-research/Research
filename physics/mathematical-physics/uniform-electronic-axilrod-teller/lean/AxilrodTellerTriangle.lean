import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
set_option maxHeartbeats 8000000
open scoped BigOperators
namespace AxilrodTeller
abbrev Vec := Fin 3 → ℝ
def dot (a b : Vec) : ℝ := ∑ i, a i * b i
noncomputable def dipoleNumerator (a : Vec) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (if i=j then dot a a else 0)-3*a i*a j

theorem trace_expand (a b c : Vec) :
    Matrix.trace (dipoleNumerator a * dipoleNumerator b * dipoleNumerator c) =
      -6 * dot a a * dot b b * dot c c +
      9*(dot c c*(dot a b)^2 + dot a a*(dot b c)^2 + dot b b*(dot c a)^2) -
      27*dot a b*dot b c*dot c a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, dipoleNumerator]
  simp only [if_true, if_neg (show (0:Fin 3) ≠ 1 by decide), if_neg (show (0:Fin 3) ≠ 2 by decide), if_neg (show (1:Fin 3) ≠ 0 by decide), if_neg (show (1:Fin 3) ≠ 2 by decide), if_neg (show (2:Fin 3) ≠ 0 by decide), if_neg (show (2:Fin 3) ≠ 1 by decide)]
  simp only [dot, Fin.sum_univ_three]
  ring

theorem signed_triangle (a b c : Vec) (h : ∀ i, a i+b i+c i=0) :
    Matrix.trace (dipoleNumerator a * dipoleNumerator b * dipoleNumerator c) =
    3*dot a a*dot b b*dot c c - 9*dot a b*dot b c*dot c a := by
  have hc : c = fun i => -a i-b i := by
    funext i
    linarith [h i]
  rw [trace_expand, hc]
  simp only [dot,Fin.sum_univ_three]
  ring

noncomputable def radius (a : Vec) := Real.sqrt (dot a a)
noncomputable def cosDirected (a b : Vec) := dot a b / (radius a * radius b)
noncomputable def dipole (a : Vec) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((radius a)^5)⁻¹ • dipoleNumerator a
theorem radius_sq (a : Vec) : (radius a)^2 = dot a a := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (a i))
theorem signed_dipole_triangle (a b c : Vec) (h : ∀ i, a i+b i+c i=0)
    (ha : radius a ≠ 0) (hb : radius b ≠ 0) (hc : radius c ≠ 0) :
    Matrix.trace (dipole a * dipole b * dipole c) =
      3*(1-3*(cosDirected a b*cosDirected b c*cosDirected c a)) /
        (radius a*radius b*radius c)^3 := by
  simp only [dipole, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [signed_triangle a b c h, ← radius_sq a, ← radius_sq b, ← radius_sq c]
  unfold cosDirected
  field_simp
  ring
noncomputable def cosInterior (a b : Vec) := -(cosDirected a b)
theorem triangle_angle_factor (a b c : Vec) (h : ∀ i, a i+b i+c i=0)
    (ha : radius a ≠ 0) (hb : radius b ≠ 0) (hc : radius c ≠ 0) :
    Matrix.trace (dipole a * dipole b * dipole c) =
      3*(1+3*(cosInterior a b*cosInterior b c*cosInterior c a)) /
        (radius a*radius b*radius c)^3 := by
  rw [signed_dipole_triangle a b c h ha hb hc]
  unfold cosInterior
  ring
#print axioms triangle_angle_factor

#print axioms signed_dipole_triangle

#print axioms trace_expand
#print axioms signed_triangle
end AxilrodTeller
