import FrohlichActualShiftedGraphForm
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
variable {V:Type*}[AddCommGroup V][Module ℂ V]

def actualRealPolar (Q:V→ℝ)(x y:V):ℝ:=(Q (x+y)-Q (x-y))/4

section
variable (Q:V→ℝ)
variable (h0:Q 0=0)
variable (hp:∀ x y,Q (x+y)+Q (x-y)=2*(Q x+Q y))
variable (hi:∀ (x y:V)(t:ℝ),Q (x+(t:ℂ)•y)=quadInterpolate (Q x) (Q y) (Q (x+y)) (Q (x-y)) t)

include h0 hp

theorem actual_Q_even(x:V):Q (-x)=Q x:=by
  have H:=hp 0 x
  simp only [zero_add,zero_sub,h0,zero_add] at H
  linarith

theorem actual_polar_symm (x y:V):actualRealPolar Q x y=actualRealPolar Q y x:=by
  unfold actualRealPolar
  rw [add_comm x y,show x-y=-(y-x) by abel,actual_Q_even Q h0 hp]

theorem actual_polar_neg_left(x y:V):actualRealPolar Q (-x) y= -actualRealPolar Q x y:=by
  unfold actualRealPolar
  rw [show -x+y=-(x-y) by abel,show -x-y=-(x+y) by abel,
    actual_Q_even Q h0 hp,actual_Q_even Q h0 hp]
  ring

theorem actual_polar_add_left(x y z:V):
    actualRealPolar Q (x+y) z=actualRealPolar Q x z+actualRealPolar Q y z:=by
  have H(a b:V):actualRealPolar Q (a+b) z+actualRealPolar Q (a-b) z=2*actualRealPolar Q a z:=by
    have P:=hp (a+z) b
    have M:=hp (a-z) b
    unfold actualRealPolar
    rw [show a+b+z=a+z+b by abel,show a-b+z=a+z-b by abel,
      show a+b-z=a-z+b by abel,show a-b-z=a-z-b by abel]
    linarith only [P,M]
  have H1:=H x y
  have H2:=H y x
  rw [add_comm y x,show y-x=-(x-y) by abel,actual_polar_neg_left Q h0 hp] at H2
  linarith only [H1,H2]

include hi in
theorem actual_polar_real_left(x y:V)(t:ℝ):
    actualRealPolar Q ((t:ℂ)•x) y=t*actualRealPolar Q x y:=by
  have H1:=hi y x t
  have H2:=hi y x (-t)
  rw [Complex.ofReal_neg,neg_smul,←sub_eq_add_neg] at H2
  rw [actual_polar_symm Q h0 hp ((t:ℂ)•x) y,actual_polar_symm Q h0 hp x y]
  unfold actualRealPolar quadInterpolate at *
  nlinarith only [H1,H2]

theorem actual_polar_diag(x:V):actualRealPolar Q x x=Q x:=by
  have H:=hp x x
  rw [sub_self,h0] at H
  unfold actualRealPolar
  rw [sub_self,h0]
  linarith only [H]

end

section
variable (Q:V→ℝ)(h0:Q 0=0)
variable (hp:∀ x y,Q (x+y)+Q (x-y)=2*(Q x+Q y))
variable (hi:∀ (x y:V)(t:ℝ),Q (x+(t:ℂ)•y)=quadInterpolate (Q x) (Q y) (Q (x+y)) (Q (x-y)) t)
variable (hI:∀x,Q (Complex.I•x)=Q x)

include hI in
theorem actual_polar_phase(x y:V):
    actualRealPolar Q (Complex.I•x) (Complex.I•y)=actualRealPolar Q x y:=by
  unfold actualRealPolar
  rw [←smul_add,←smul_sub,hI,hI]

include h0 hp hI in
theorem actual_polar_i_left(x y:V):
    actualRealPolar Q (Complex.I•x) y= -actualRealPolar Q x (Complex.I•y):=by
  have H:=actual_polar_phase Q hI x (Complex.I•y)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul] at H
  have Hn:=actual_polar_neg_left Q h0 hp y (Complex.I•x)
  rw [actual_polar_symm Q h0 hp (-y) (Complex.I•x),actual_polar_symm Q h0 hp y (Complex.I•x)] at Hn
  linarith only [H,Hn]

def actualComplexPolar (Q:V→ℝ)(x y:V):ℂ:=
  (actualRealPolar Q x y:ℂ)-Complex.I*(actualRealPolar Q x (Complex.I•y):ℂ)

include h0 hp in
theorem actual_complex_polar_diag (x:V):(actualComplexPolar Q x x).re=Q x:=by
  simp [actualComplexPolar,actual_polar_diag Q h0 hp]

include h0 hp hI in
theorem actual_complex_polar_conj (x y:V):
    (starRingEnd ℂ) (actualComplexPolar Q y x)=actualComplexPolar Q x y:=by
  have h:=actual_polar_symm Q h0 hp x y
  have hI':actualRealPolar Q y (Complex.I•x)= -actualRealPolar Q x (Complex.I•y):=
    (actual_polar_symm Q h0 hp y (Complex.I•x)).trans (actual_polar_i_left Q h0 hp hI x y)
  apply Complex.ext <;> simp [actualComplexPolar,Complex.star_def,Complex.mul_re,Complex.mul_im,h,hI']

include h0 hp in
theorem actual_complex_polar_add_left (x y z:V):
    actualComplexPolar Q (x+y) z=actualComplexPolar Q x z+actualComplexPolar Q y z:=by
  unfold actualComplexPolar
  simp_rw [actual_polar_add_left Q h0 hp]
  push_cast
  ring

include h0 hp hi hI in
theorem actual_polar_complex_smul (x y:V)(c:ℂ):
    actualRealPolar Q (c•x) y=c.re*actualRealPolar Q x y-c.im*actualRealPolar Q x (Complex.I•y):=by
  have hc:c=(c.re:ℂ)+(c.im:ℂ)*Complex.I:=by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  conv_lhs => rw [hc,add_smul,mul_smul]
  rw [actual_polar_add_left Q h0 hp,
    actual_polar_real_left Q h0 hp hi,actual_polar_real_left Q h0 hp hi,
    actual_polar_i_left Q h0 hp hI]
  ring

include h0 hp hi hI in
theorem actual_complex_polar_smul_left (x y:V)(c:ℂ):
    actualComplexPolar Q (c•x) y=(starRingEnd ℂ) c*actualComplexPolar Q x y:=by
  unfold actualComplexPolar
  rw [actual_polar_complex_smul Q h0 hp hi hI x y c,
    actual_polar_complex_smul Q h0 hp hi hI x (Complex.I•y) c,smul_smul,Complex.I_mul_I,neg_one_smul]
  have H:actualRealPolar Q x (-y)= -actualRealPolar Q x y:=by
    rw [actual_polar_symm Q h0 hp x (-y),actual_polar_neg_left Q h0 hp,actual_polar_symm Q h0 hp y x]
  rw [H]
  apply Complex.ext <;> simp [Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring

end
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_complex_polar_diag
#print axioms NeutralFrohlichFock.actual_complex_polar_conj
#print axioms NeutralFrohlichFock.actual_complex_polar_add_left
#print axioms NeutralFrohlichFock.actual_complex_polar_smul_left
