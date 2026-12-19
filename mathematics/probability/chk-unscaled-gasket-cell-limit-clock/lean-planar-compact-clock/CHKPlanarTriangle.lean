import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace CHKClock
noncomputable def e1Chord : ℝ × ℝ := (1,0)
noncomputable def e2Chord : ℝ × ℝ := (1/2,Real.sqrt 3/2)

noncomputable def planarAffine (a b c : ℝ) (z : ℝ×ℝ) : ℝ :=
  a+(b-a)*z.1+((2*c-a-b)/Real.sqrt 3)*z.2

theorem planarAffine_nodes (a b c : ℝ) :
    planarAffine a b c 0 = a ∧ planarAffine a b c e1Chord = b ∧
    planarAffine a b c e2Chord = c := by
  have h3 : (0:ℝ)<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  dsimp [planarAffine,e1Chord,e2Chord]
  simp only [mul_zero,add_zero]
  refine ⟨trivial,by ring,?_⟩
  field_simp
  ring

noncomputable def planarTriangleEnergy (a b c : ℝ) :=
  (Real.sqrt 3/4)*((b-a)^2+((2*c-a-b)/Real.sqrt 3)^2)

theorem planar_triangle_energy_eq (a b c : ℝ) :
    planarTriangleEnergy a b c =
      ((b-a)^2+(c-a)^2+(c-b)^2)/(2*Real.sqrt 3) := by
  have h3 : (0:ℝ)<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold planarTriangleEnergy
  field_simp
  linear_combination 2*(a^2+b^2-2*a*b) * hs
end CHKClock
