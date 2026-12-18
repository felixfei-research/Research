import CDBipQubit

open Complex
noncomputable section
namespace CDBipartite

def fromSpin (u v : ℂ) : ℝ×ℝ×ℝ :=
  (2*rad*(v*star u).re,2*rad*(v*star u).im,rad*(Complex.normSq u-Complex.normSq v))

theorem fromSpin_actual (u v : ℂ) (h : Complex.normSq u+Complex.normSq v=1) :
    let p := fromSpin u v
    p∈omega ∧ blochA p.2.2=Complex.normSq u ∧ blochB p.2.2=Complex.normSq v ∧
      blochC p.1 p.2.1=v*star u := by
  dsimp only [fromSpin]
  have hr : rad≠0 := rad_pos.ne'
  have hK : (v*star u).re^2+(v*star u).im^2=Complex.normSq u*Complex.normSq v := by
    rw [sq, sq,←Complex.normSq_apply,Complex.normSq_mul]
    simp [mul_comm]
  have hL : (Complex.normSq u+Complex.normSq v)^2=1 := by rw [h]; norm_num
  refine ⟨?_,?_,?_,?_⟩
  · change (2*rad*(v*star u).re)^2 + (2*rad*(v*star u).im)^2 +
      (rad*(Complex.normSq u-Complex.normSq v))^2=3
    calc
      _ = rad^2*(4*((v*star u).re^2+(v*star u).im^2)+(Complex.normSq u-Complex.normSq v)^2) := by ring
      _ = 3 := by
        rw [rad_sq,hK]
        linear_combination 3*hL
  · unfold blochA
    field_simp
    linear_combination -h
  · unfold blochB
    field_simp
    linear_combination -h
  · apply Complex.ext
    · have hf := (bloch_offdiag_parts (2*rad*(v*star u).re) (2*rad*(v*star u).im)).1
      rw [hf]
      field_simp
    · have hf := (bloch_offdiag_parts (2*rad*(v*star u).re) (2*rad*(v*star u).im)).2
      rw [hf]
      field_simp

#print axioms fromSpin_actual
end CDBipartite
