import WassersteinHermiteLineAlgebraDraft
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow

open scoped RealInnerProductSpace
noncomputable section
namespace WassersteinHermite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure CubicTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))
  symm12 (x y z : E) : form x y z=form y x z
  symm23 (x y z : E) : form x y z=form x z y

def CubicTensor.bilin (K : CubicTensor E) (x y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (K.form x y)

def CubicTensor.cubic (K : CubicTensor E) (x : E) : ℝ := K.form x x x

theorem CubicTensor.inner_bilin (K : CubicTensor E) (x y z : E) : inner ℝ (K.bilin x y) z = K.form x y z :=
  InnerProductSpace.toDual_symm_apply

theorem CubicTensor.bilin_comm (K : CubicTensor E) (x y : E) : K.bilin x y=K.bilin y x := by
  unfold CubicTensor.bilin
  congr 1
  ext z
  exact K.symm12 x y z

theorem CubicTensor.bilin_add_right (K : CubicTensor E) (x y z : E) :
    K.bilin x (y+z)=K.bilin x y+K.bilin x z := by unfold CubicTensor.bilin; rw [map_add,map_add]

theorem CubicTensor.bilin_smul_right (K : CubicTensor E) (x y : E) (r : ℝ) :
    K.bilin x (r • y)=r • K.bilin x y := by unfold CubicTensor.bilin; rw [map_smul,map_smul]

theorem CubicTensor.bilin_add_left (K : CubicTensor E) (x y z : E) :
    K.bilin (x+y) z=K.bilin x z+K.bilin y z := by
  rw [K.bilin_comm (x+y) z,K.bilin_add_right,K.bilin_comm z x,K.bilin_comm z y]

theorem CubicTensor.bilin_smul_left (K : CubicTensor E) (x y : E) (r : ℝ) :
    K.bilin (r • x) y=r • K.bilin x y := by
  rw [K.bilin_comm (r • x) y,K.bilin_smul_right,K.bilin_comm y x]

theorem CubicTensor.cubic_add_smul (K : CubicTensor E) (x e : E) (t : ℝ) :
    K.cubic (x+t • e)=K.cubic x+3*t*K.form x x e+3*t^2*K.form x e e+t^3*K.cubic e := by
  unfold CubicTensor.cubic
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [K.symm23 x e x,K.symm12 e x x,K.symm23 x e x,
    K.symm12 e x e,K.symm23 e e x,K.symm12 e x e]
  ring

theorem CubicTensor.bilin_diag_line (K : CubicTensor E) (x e : E) (t : ℝ) :
    K.bilin (x+t • e) (x+t • e)=K.bilin x x+(2*t) • K.bilin x e+t^2 • K.bilin e e := by
  simp only [K.bilin_add_left,K.bilin_add_right,K.bilin_smul_left,
    K.bilin_smul_right,K.bilin_comm e x,smul_smul,pow_two]
  module

theorem CubicTensor.cubic_polarization (K : CubicTensor E) (x y z : E) :
    6*K.form x y z = K.cubic (x+y+z)-K.cubic (x+y)-K.cubic (x+z)-K.cubic (y+z)+
      K.cubic x+K.cubic y+K.cubic z := by
  unfold CubicTensor.cubic
  simp only [map_add,ContinuousLinearMap.add_apply]
  rw [K.symm23 x z y, K.symm12 y x z, K.symm23 y z x, K.symm12 y x z,
    K.symm12 z x y, K.symm12 z y x, K.symm23 y z x, K.symm12 y x z, K.symm23 x z y]
  ring

theorem CubicTensor.cubic_line_derivative (K : CubicTensor E) (x e : E) (t : ℝ) :
    HasDerivAt (fun s => K.cubic (x+s • e)) (3*K.form (x+t • e) (x+t • e) e) t := by
  have h1 := (hasDerivAt_id t).const_mul (3*K.form x x e)
  have h2 := ((hasDerivAt_id t).pow 2).const_mul (3*K.form x e e)
  have h3 := ((hasDerivAt_id t).pow 3).const_mul (K.cubic e)
  convert (((h1.const_add (K.cubic x)).add h2).add h3) using 1
  · funext s
    rw [K.cubic_add_smul]
    simp only [id_eq,Pi.add_apply,Pi.pow_apply]
    ring
  · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,map_add,map_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,CubicTensor.cubic]
    rw [K.symm12 e x e]
    ring

#print axioms CubicTensor.cubic_polarization
end WassersteinHermite
