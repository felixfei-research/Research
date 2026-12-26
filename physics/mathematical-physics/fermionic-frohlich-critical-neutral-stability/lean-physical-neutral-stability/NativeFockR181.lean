import NativeFockR180
noncomputable section
set_option maxHeartbeats 2000000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

def physicalGaussian (t:ℝ)(x:PhysSpace):ℝ:=Real.exp (-(Real.pi*t*‖x‖^2))
def physicalGaussianHat (t:ℝ)(k:PhysSpace):ℝ:=t^(-3/2:ℝ)*Real.exp (-(Real.pi*‖k‖^2/t))

theorem physical_gaussian_laplace (r:ℝ)(hr:0<r):
    (∫t in Ioi (0:ℝ),Real.exp (-(Real.pi*t*r^2)))=(Real.pi*r^2)⁻¹:=by
  have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (r:=Real.pi*r^2) (by norm_num) (by positivity)
  have H:(fun t:ℝ=>Real.exp (-(Real.pi*t*r^2)))=(fun t:ℝ=>t^(1-1:ℝ)*Real.exp (-(Real.pi*r^2*t))):=by
    funext t
    rw [sub_self,Real.rpow_zero,one_mul]
    congr 1
    ring
  rw [H,h,Real.Gamma_one,Real.rpow_one,mul_one,one_div]

theorem physical_gaussian_laplace_integrable (r:ℝ)(hr:0<r):
    IntegrableOn (fun t:ℝ=>Real.exp (-(Real.pi*t*r^2))) (Ioi 0):=by
  by_contra H
  have h:=physical_gaussian_laplace r hr
  rw [integral_undef H] at h
  exact (inv_pos.mpr (by positivity:0<Real.pi*r^2)).ne' h.symm

theorem physical_gaussian_hat_laplace (r:ℝ)(hr:0<r):
    (∫t in Ioi (0:ℝ),t^(-3/2:ℝ)*Real.exp (-(Real.pi*r^2/t)))=r⁻¹:=by
  let g:=fun t:ℝ=>t^(-3/2:ℝ)*Real.exp (-(Real.pi*r^2/t))
  rw [←integral_comp_rpow_Ioi g (p:=(-1:ℝ)) (by norm_num)]
  have H:(∫t in Ioi (0:ℝ),(abs (-1:ℝ)*t^((-1:ℝ)-1))•g (t^(-1:ℝ)))=
      ∫t in Ioi (0:ℝ),t^((1/2:ℝ)-1)*Real.exp (-(Real.pi*r^2*t)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht':0<t:=ht
    dsimp [g]
    rw [abs_neg,abs_one,one_mul]
    rw [←Real.rpow_mul ht'.le]
    rw [←mul_assoc,←Real.rpow_add ht']
    have hPow:(-1:ℝ)-1+(-1)*(-3/2)=1/2-1:=by norm_num
    rw [hPow,Real.rpow_neg_one,div_inv_eq_mul]
  rw [H,Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(1/2:ℝ)) (r:=Real.pi*r^2) (by norm_num) (by positivity),Real.Gamma_one_half_eq]
  rw [one_div,←Real.sqrt_eq_rpow,Real.sqrt_inv,Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq hr.le]
  field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne',hr.ne']

theorem physical_gaussian_hat_laplace_integrable (r:ℝ)(hr:0<r):
    IntegrableOn (fun t:ℝ=>t^(-3/2:ℝ)*Real.exp (-(Real.pi*r^2/t))) (Ioi 0):=by
  by_contra H
  have h:=physical_gaussian_hat_laplace r hr
  rw [integral_undef H] at h
  exact (inv_pos.mpr hr).ne' h.symm

theorem physical_gaussian_fourier (t:ℝ)(ht:0<t)(k:PhysSpace):
    𝓕 (fun x:PhysSpace=>(physicalGaussian t x:ℂ)) k=(physicalGaussianHat t k:ℂ):=by
  have hdim:Module.finrank ℝ PhysSpace=3:=by simp [PhysSpace]
  have h:=fourierIntegral_gaussian_innerProductSpace (b:=(Real.pi*t:ℝ)) (V:=PhysSpace) (by
    rw [Complex.ofReal_re];positivity) k
  have hF:(fun x:PhysSpace=>(physicalGaussian t x:ℂ))=
      (fun x:PhysSpace=>Complex.exp (-(↑(Real.pi*t):ℂ)*↑‖x‖^2)):=by
    funext x
    unfold physicalGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hF,h,hdim]
  unfold physicalGaussianHat
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  have hB:(↑Real.pi:ℂ)/(↑Real.pi*↑t)=↑(t⁻¹):=by
    push_cast
    field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero,show (t:ℂ)≠0 by exact_mod_cast ht.ne']
  rw [hB,show ((3:ℕ):ℂ)/2=↑(3/2:ℝ) by norm_num,←Complex.ofReal_cpow (inv_nonneg.mpr ht.le) (3/2:ℝ)]
  rw [←Real.rpow_neg_one t,←Real.rpow_mul ht.le]
  norm_num only [neg_mul,one_mul]
  congr 2
  push_cast
  field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero,show (t:ℂ)≠0 by exact_mod_cast ht.ne']

end NeutralFrohlichFock
