import WassersteinHermiteCubicDraft

noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1500000 in
theorem CubicTensor.perpendicular_cubic_zero (K : CubicTensor E)
    (hGrad : ∀ x e : E, K.cubic x * inner ℝ (K.bilin x x) (K.bilin x e) =
      (inner ℝ (K.bilin x x) (K.bilin x x)) * K.form x x e)
    (x e : E) (hE : K.cubic e≠0) (hperp : K.form x e e=0) :
    K.cubic x=0 ∧ K.form x x e=0 := by
  let u := K.bilin x x
  let v := K.bilin x e
  let w := K.bilin e e
  let H := K.cubic e
  let A := inner ℝ w w
  let B := (3*K.form x x e)/H
  let C := K.cubic x/H
  let a := 4*inner ℝ v w/A
  let b := (4*inner ℝ v v+2*inner ℝ u w)/A
  let c := 4*inner ℝ u v/A
  let d := inner ℝ u u/A
  have hA : A≠0 := by
    intro hz
    have he : w=0 := inner_self_eq_zero.mp hz
    apply hE
    rw [show K.cubic e=inner ℝ w e from (K.inner_bilin e e e).symm,he,inner_zero_left]
  have hA₀ : A*A⁻¹=1 := mul_inv_cancel₀ hA
  have hH₀ : H*H⁻¹=1 := mul_inv_cancel₀ hE
  have hLine (t : ℝ) : K.cubic (x+t • e)=H*(t^3+B*t+C) := by
    rw [K.cubic_add_smul,hperp]
    dsimp [B,C,H]
    field_simp [hE]
    ring
  have hLine' (t : ℝ) : K.form (x+t • e) (x+t • e) e=H*(3*t^2+B)/3 := by
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [K.symm12 e x e,hperp]
    change _ = H * (3 * t^2 + (3 * K.form x x e / H)) / 3
    field_simp [show H≠0 from hE]
    dsimp [H,CubicTensor.cubic]
    ring
  have hQ (t : ℝ) : K.bilin (x+t • e) e=v+t • w := by rw [K.bilin_add_left,K.bilin_smul_left]
  have hN (t : ℝ) : inner ℝ (K.bilin (x+t • e) (x+t • e)) (K.bilin (x+t • e) (x+t • e)) =
      A*(t^4+a*t^3+b*t^2+c*t+d) := by
    rw [K.bilin_diag_line]
    change inner ℝ (u+(2*t) • v+t^2 • w) (u+(2*t) • v+t^2 • w)=_
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    simp only [show inner ℝ v u=inner ℝ u v from real_inner_comm _ _,
      show inner ℝ w u=inner ℝ u w from real_inner_comm _ _,
      show inner ℝ w v=inner ℝ v w from real_inner_comm _ _]
    dsimp [A,a,b,c,d] at *
    field_simp [hA]
    ring
  have hN' (t : ℝ) : inner ℝ (K.bilin (x+t • e) (x+t • e)) (K.bilin (x+t • e) e) =
      A*(4*t^3+3*a*t^2+2*b*t+c)/4 := by
    rw [K.bilin_diag_line,hQ]
    change inner ℝ (u+(2*t) • v+t^2 • w) (v+t • w)=_
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    simp only [show inner ℝ w v=inner ℝ v w from real_inner_comm _ _]
    dsimp [A,a,b,c,d] at *
    field_simp [hA]
    ring
  have he (t : ℝ) : 3*(t^3+B*t+C)*(4*t^3+3*a*t^2+2*b*t+c) =
        4*(t^4+a*t^3+b*t^2+c*t+d)*(3*t^2+B) := by
    have he := hGrad (x+t • e) e
    rw [hLine,hLine',hN,hN'] at he
    have hh : H*A≠0 := mul_ne_zero hE hA
    apply mul_left_cancel₀ hh
    nlinarith only [he]
  obtain ⟨hB,hC⟩ := depressed_cubic_from_quartic_gradient B C a b c d he
  exact ⟨(div_eq_zero_iff.mp hC).resolve_right hE,
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hB).resolve_right hE)).resolve_left (by norm_num)⟩

set_option maxHeartbeats 1400000 in
theorem CubicTensor.cubic_cube_of_homogeneous_eikonal (K : CubicTensor E)
    (hGrad : ∀ x e : E, K.cubic x * inner ℝ (K.bilin x x) (K.bilin x e) =
      (inner ℝ (K.bilin x x) (K.bilin x x)) * K.form x x e) :
    ∃ (c : ℝ) (l : E →L[ℝ] ℝ), ∀ x, K.cubic x=c*(l x)^3 := by
  by_cases hZ : ∀ x, K.cubic x=0
  · exact ⟨0,0,fun x=>by simp [hZ]⟩
  push_neg at hZ
  obtain ⟨e,he⟩ := hZ
  let l := (K.cubic e)⁻¹ • K.form e e
  refine ⟨K.cubic e,l,?_⟩
  intro x
  let z := x-l x • e
  have hZ : K.form z e e=0 := by
    dsimp [z,l,CubicTensor.cubic]
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [K.symm12 x e e,K.symm23 e x e]
    field_simp [show K.form e e e≠0 from he]
    <;> ring
  obtain ⟨hz,hzx⟩ := K.perpendicular_cubic_zero hGrad z e he hZ
  have hE : z+l x • e=x := sub_add_cancel _ _
  rw [← hE,K.cubic_add_smul,hz,hzx,hZ]
  have hl : l (z+l x • e)=l x := congrArg l hE
  rw [hl]
  ring

#print axioms CubicTensor.cubic_cube_of_homogeneous_eikonal
end WassersteinHermite
