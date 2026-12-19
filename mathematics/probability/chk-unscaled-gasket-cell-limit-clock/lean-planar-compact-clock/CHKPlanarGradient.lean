import CHKPlanarTrace
open WithLp
namespace CHKClock

noncomputable def faceGradient (a b c : ℝ) (down : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if down then (-1:ℝ) else 1) •
    WithLp.toLp 2 (![b-a,(2*c-a-b)/Real.sqrt 3] : Fin 2→ℝ)

noncomputable def wedgeGradient (u : ConeNode 2→ℝ) (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let x := ⌊s⌋₊
  let y := ⌊t⌋₊
  let U a b := u (pairNode a b)
  if (s-(x:ℝ))+(t-(y:ℝ))≤1 then faceGradient (U x y) (U (x+1) y) (U x (y+1)) false
  else faceGradient (U (x+1) (y+1)) (U x (y+1)) (U (x+1) y) true

theorem faceGradient_sq (a b c : ℝ) (d : Bool) :
    ‖faceGradient a b c d‖^2=(b-a)^2+((2*c-a-b)/Real.sqrt 3)^2 := by
  cases d <;> simp [faceGradient,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,sq_abs]

theorem faceGradient_energy (a b c : ℝ) (d : Bool) :
    (Real.sqrt 3/4)*‖faceGradient a b c d‖^2=planarTriangleEnergy a b c := by
  rw [faceGradient_sq]
  rfl

/-- Orthogonal directions are reconstructed from the two 60-degree
differences. Used with Taylor remainders for the two unit sides. -/
theorem face_gradient_remainder (a b c p q U : ℝ) (hU : 0≤U)
    (hb : |b-a-p|≤U) (hc : |c-a-(p/2+Real.sqrt 3*q/2)|≤U) :
    ‖faceGradient a b c false-WithLp.toLp 2 (![p,q] : Fin 2→ℝ)‖ ≤ 3*U := by
  have hr : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr1 : 1≤Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  let e1 := b-a-p
  let e2 := c-a-(p/2+Real.sqrt 3*q/2)
  have he : faceGradient a b c false-WithLp.toLp 2 (![p,q] : Fin 2→ℝ)=
      WithLp.toLp 2 (![e1,(2*e2-e1)/Real.sqrt 3] : Fin 2→ℝ) := by
    ext i
    fin_cases i <;> simp [faceGradient,PiLp.sub_apply,e1,e2] <;> field_simp <;> ring
  have hlarge : Real.sqrt 3≥3/2 := by
    apply le_of_sq_le_sq _ hr.le
    · rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]; norm_num
  have h2 : |(2*e2-e1)/Real.sqrt 3|≤2*U := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    have hA : |2*e2-e1|≤2*|e2|+|e1| := by
      simpa [abs_mul] using (abs_sub_le (2*e2) 0 e1)
    exact hA.trans (by nlinarith only [hb,hc,hU,mul_le_mul_of_nonneg_right hlarge hU])
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,sq_abs]
  nlinarith only [sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2,
    sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2,sq_nonneg U]
end CHKClock
