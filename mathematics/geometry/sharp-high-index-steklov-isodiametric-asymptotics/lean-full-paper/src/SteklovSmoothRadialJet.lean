import SteklovPhysicalRadialSector
import SteklovRadialWeightedTrace

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovSmoothGradientSq (u : Plane→ℝ) (z : Plane) : ℝ :=
    (fderiv ℝ u z (EuclideanSpace.single (0:Fin 2) (1:ℝ)))^2+
      (fderiv ℝ u z (EuclideanSpace.single (1:Fin 2) (1:ℝ)))^2

theorem steklov_smooth_gradient_nonneg (u : Plane→ℝ) (z : Plane) :
    0≤steklovSmoothGradientSq u z := by unfold steklovSmoothGradientSq; positivity

theorem steklov_smooth_gradient_continuous {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (steklovSmoothGradientSq u) := by
  unfold steklovSmoothGradientSq
  exact ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2 |>.add
    (((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2)

theorem steklov_cart_basis (x y : ℝ) :
    planeCart x y =
      x • EuclideanSpace.single (0:Fin 2) (1:ℝ)+y • EuclideanSpace.single (1:Fin 2) (1:ℝ) := by
  apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
  funext i
  fin_cases i <;> simp [planeCart,EuclideanSpace.single_apply,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply]

theorem steklov_square_dir_eval (A : Plane→L[ℝ]ℝ) (i : Fin 4) {t : ℝ}
    (ht : t∈Icc (-1:ℝ) 1) :
    (A (steklovSquareDir i t))^2≤2*((A (EuclideanSpace.single (0:Fin 2) (1:ℝ)))^2+
      (A (EuclideanSpace.single (1:Fin 2) (1:ℝ)))^2) := by
  let a:=A (EuclideanSpace.single (0:Fin 2) (1:ℝ))
  let b:=A (EuclideanSpace.single (1:Fin 2) (1:ℝ))
  have ht2 : t^2≤1 := by nlinarith [mul_nonneg (show 0≤1-t by linarith [ht.2]) (show 0≤1+t by linarith [ht.1])]
  have ha : (t*a)^2≤a^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht2 (sq_nonneg a)]
  have hb : (t*b)^2≤b^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht2 (sq_nonneg b)]
  fin_cases i
  · change (A (steklovSquareDir 0 t))^2≤2*(a^2+b^2)
    rw [steklov_square_dir_zero,steklov_cart_basis,map_add,map_smul,map_smul,one_smul,smul_eq_mul]
    change (a+t*b)^2≤_
    nlinarith [sq_nonneg (a-t*b)]
  · change (A (steklovSquareDir 1 t))^2≤2*(a^2+b^2)
    rw [steklov_square_dir_one,steklov_cart_basis,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change ((-1)*a+t*b)^2≤_
    nlinarith [sq_nonneg (a+t*b)]
  · change (A (steklovSquareDir 2 t))^2≤2*(a^2+b^2)
    rw [steklov_square_dir_two,steklov_cart_basis,map_add,map_smul,map_smul,one_smul,smul_eq_mul]
    change (t*a+b)^2≤_
    nlinarith [sq_nonneg (t*a-b)]
  · change (A (steklovSquareDir 3 t))^2≤2*(a^2+b^2)
    rw [steklov_square_dir_three,steklov_cart_basis,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change (t*a+(-1)*b)^2≤_
    nlinarith [sq_nonneg (t*a+b)]

def steklovRadialFun (u : Plane→ℝ) (c : Plane) (i : Fin 4) (t : ℝ) (r : ℝ) : ℝ :=
  u (c+r • steklovSquareDir i t)

def steklovRadialDeriv (u : Plane→ℝ) (c : Plane) (i : Fin 4) (t : ℝ) (r : ℝ) : ℝ :=
  fderiv ℝ u (c+r • steklovSquareDir i t) (steklovSquareDir i t)

theorem steklov_radial_fun_cont {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    (c : Plane) (i : Fin 4) (t : ℝ) : Continuous (steklovRadialFun u c i t) := by
  unfold steklovRadialFun
  exact hu.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))

theorem steklov_radial_deriv_cont {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    (c : Plane) (i : Fin 4) (t : ℝ) : Continuous (steklovRadialDeriv u c i t) := by
  unfold steklovRadialDeriv
  exact ((hu.continuous_fderiv (by norm_num)).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

theorem steklov_radial_fun_hasDeriv {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    (c : Plane) (i : Fin 4) (t r : ℝ) :
    HasDerivAt (steklovRadialFun u c i t) (steklovRadialDeriv u c i t r) r := by
  unfold steklovRadialFun steklovRadialDeriv
  have hh : HasDerivAt (fun x : ℝ=>c+x • steklovSquareDir i t) (steklovSquareDir i t) r := by
    simpa using ((hasDerivAt_id r).smul_const (steklovSquareDir i t)).const_add c
  exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt r hh

theorem steklov_radial_deriv_bound (u : Plane→ℝ) (c : Plane) (i : Fin 4) {t : ℝ}
    (ht : t∈Icc (-1:ℝ) 1) (r : ℝ) :
    (steklovRadialDeriv u c i t r)^2 ≤
      2*steklovSmoothGradientSq u (c+r • steklovSquareDir i t) :=
  steklov_square_dir_eval _ i ht

#print axioms steklov_smooth_gradient_continuous
#print axioms steklov_square_dir_eval
#print axioms steklov_radial_fun_hasDeriv
#print axioms steklov_radial_deriv_bound
end SharpSteklov
