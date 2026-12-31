import ThreeQubitStrictPPT24
import CDArcQuantified

open Polynomial Filter
open scoped Topology BigOperators
noncomputable section
namespace ChenDokovic

theorem qPlane_two_basic_pieces (a b : ℝ) :
    qPlaneState24 a b ∈ multiSeparableCone24 (fun _ : Fin 3=>Bool) ↔
      (2*a^2≤1 ∧ b^2≤1) ∨ b^2≤4*a^2*(1-a^2) := by
  rw [qPlaneState24_cone_iff]
  constructor
  · rintro ⟨C,hC0,hC1,hCa,hCb⟩
    by_cases h : 2*a^2≤1
    · left; exact ⟨h,by nlinarith [sq_nonneg (2*C-1)]⟩
    · right
      have hprod := mul_nonneg (sub_nonneg.mpr hCa) (show 0≤C+a^2-1 by linarith)
      nlinarith
  · rintro (⟨ha,hb⟩|h)
    · exact ⟨1/2,by norm_num,by norm_num,by linarith,by linarith⟩
    · refine ⟨a^2,sq_nonneg _,?_,le_rfl,h⟩
      by_contra! hi
      have hneg := mul_neg_of_pos_of_neg (show 0<4*a^2 by linarith) (show 1-a^2<0 by linarith)
      nlinarith [sq_nonneg b]

theorem qPlane_arc_test_eval (p : MvPolynomial (Fin 2) ℝ) (u t : ℝ) :
    actualArcTest p u t = MvPolynomial.eval ![cdArcA24 u,cdArcB24 u+t] p := by
  change MvPolynomial.eval (actualArcValues u t) p = _
  apply congrArg (fun v : Fin 2 → ℝ => MvPolynomial.eval v p)
  funext i
  fin_cases i <;> simp [actualArcValues,cdArcA24,cdArcB24]

#print axioms qPlane_two_basic_pieces
#print axioms qPlane_arc_test_eval
end ChenDokovic
