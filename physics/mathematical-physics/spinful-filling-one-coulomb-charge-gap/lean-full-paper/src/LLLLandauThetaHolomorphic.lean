import LLLLandauKernelCoefficient
import LLLThetaCompressionY
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
set_option maxHeartbeats 800000

def landauCenter (a L : ℝ) (l n : ℤ) := (l:ℝ)*a+(n:ℝ)*L

def landauHolTerm (a L : ℝ) (l n : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (((-(landauCenter a L l n)^2/2:ℝ):ℂ)+(landauCenter a L l n:ℂ)*z)

def landauHol (a L : ℝ) (l : ℤ) (z : ℂ) := ∑' n : ℤ, landauHolTerm a L l n z

theorem landau_hol_bound (a L : ℝ) (l n : ℤ) (R : ℝ) (hR : 0≤R)
    (z : ℂ) (hz : ‖z‖≤R) :
    ‖landauHolTerm a L l n z‖ ≤
      Real.exp (R^2+((l:ℝ)*a)^2/4)*gridTerm (1/8) L 0 n := by
  unfold landauHolTerm gridTerm
  rw [Complex.norm_exp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,zero_mul,sub_zero,zero_add]
  have hzr : z.re^2≤R^2 := by
    have h := (Complex.abs_re_le_norm z).trans hz
    nlinarith [mul_nonneg (show 0≤R-|z.re| by linarith) (show 0≤R+|z.re| by positivity),sq_abs z.re]
  unfold landauCenter
  nlinarith [sq_nonneg (((l:ℝ)*a+(n:ℝ)*L)/2-z.re),sq_nonneg ((l:ℝ)*a+(n:ℝ)*L/2)]

theorem landau_hol_entire {a L : ℝ} (hL : 1≤L) (l : ℤ) :
    Differentiable ℂ (landauHol a L l) := by
  intro z
  let R : ℝ := ‖z‖+1
  obtain ⟨_,h⟩ := alias_uniform_sum (by norm_num : (0:ℝ)<1/8)
  have H := (h L 0 hL (by simp; linarith)).1.mul_left (Real.exp (R^2+((l:ℝ)*a)^2/4))
  have hdiff (n : ℤ) : Differentiable ℂ (landauHolTerm a L l n) := by
    unfold landauHolTerm
    fun_prop
  have bound (n : ℤ) (w : ℂ) (hw : w∈Metric.ball (0:ℂ) R) :
      ‖landauHolTerm a L l n w‖≤Real.exp (R^2+((l:ℝ)*a)^2/4)*gridTerm (1/8) L 0 n := by
    rw [Metric.mem_ball,dist_zero_right] at hw
    exact landau_hol_bound a L l n R (by unfold R; positivity) w hw.le
  have E := Complex.differentiableOn_tsum_of_summable_norm H
    (fun n=>(hdiff n).differentiableOn) Metric.isOpen_ball bound
  have hz : z∈Metric.ball (0:ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right]
    unfold R
    linarith
  exact (E z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)

def landauThetaConstant (L : ℝ) : ℂ := (Real.sqrt L:ℂ)⁻¹/(Real.sqrt (Real.sqrt Real.pi):ℂ)

theorem landau_theta_hol_formula (a L : ℝ) (l : ℤ) (x y : ℝ) :
    torusTheta a L l x y =
      landauThetaConstant L*(Real.exp (-x^2/2):ℂ)*landauHol a L l ((x:ℂ)-I*(y:ℂ)) := by
  unfold torusTheta landauThetaConstant landauHol
  rw [div_eq_mul_inv]
  have E (n : ℤ) : thetaSummand a L l n x y =
      (Real.sqrt (Real.sqrt Real.pi):ℂ)⁻¹*(Real.exp (-x^2/2):ℂ)*landauHolTerm a L l n ((x:ℂ)-I*(y:ℂ)) := by
    unfold thetaSummand landauHolTerm landauCenter
    rw [oscillator_zero_explicit]
    push_cast
    rw [div_eq_mul_inv]
    let C : ℂ := (l:ℂ)*(a:ℂ)+(n:ℂ)*(L:ℂ)
    let U : ℂ := -((x:ℂ)-C)^2/2
    let V : ℂ := -I*C*(y:ℂ)
    let X : ℂ := -(x:ℂ)^2/2
    let Y : ℂ := -C^2/2+C*((x:ℂ)-I*(y:ℂ))
    let D : ℂ := (Real.sqrt (Real.sqrt Real.pi):ℂ)⁻¹
    change Complex.exp U*D*Complex.exp V=D*Complex.exp X*Complex.exp Y
    have H : U+V=X+Y := by dsimp [U,V,X,Y];ring
    calc
      _ = D*Complex.exp (U+V) := by rw [Complex.exp_add];ring
      _ = _ := by rw [H,Complex.exp_add];ring
  simp_rw [E,mul_assoc,tsum_mul_left]

theorem landau_theta_smooth {a L : ℝ} (hL : 1≤L) (l : ℤ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => torusTheta a L l p.1 p.2) := by
  simp_rw [landau_theta_hol_formula]
  have hh : ContDiff ℝ 2 (landauHol a L l) :=
    ((landau_hol_entire hL l).contDiff (n:=2)).restrict_scalars ℝ
  have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1:ℂ)-I*(p.2:ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  have hwR : ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.exp (-p.1^2/2)) := by fun_prop
  have hw : ContDiff ℝ 2 (fun p : ℝ × ℝ => (Real.exp (-p.1^2/2):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hwR
  exact (contDiff_const.mul hw).mul (hh.comp hc)

#print axioms landau_hol_entire
#print axioms landau_theta_hol_formula
#print axioms landau_theta_smooth
end
end LLLCharge
