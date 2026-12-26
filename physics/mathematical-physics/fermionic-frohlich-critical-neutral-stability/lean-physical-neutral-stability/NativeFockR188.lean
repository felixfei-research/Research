import NativeFockR185
import NativeFockR186
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

def physicalMomentumTransform (f:V→ℂ)(k:V):ℂ:=
  physicalDilationFactor V physicalMomentumScale • 𝓕 f (physicalMomentumScale•k)

def physicalMomentumSchwartz (f:𝓢(V,ℂ)):𝓢(V,ℂ):=
  (physicalDilationFactor V physicalMomentumScale:ℂ) • physicalSchwartzScale physicalMomentumScale physical_momentum_scale_pos
    ((SchwartzMap.fourierTransformCLE ℂ) f)

theorem physical_momentum_schwartz_apply (f:𝓢(V,ℂ))(k:V):
    physicalMomentumSchwartz f k=physicalMomentumTransform f k:=by
  unfold physicalMomentumSchwartz physicalMomentumTransform
  rw [SchwartzMap.smul_apply,physical_schwartz_scale_apply]
  rfl

theorem physical_momentum_transform_phase (f:V→ℂ)(k:V):
    physicalMomentumTransform f k=(physicalDilationFactor V physicalMomentumScale:ℂ)•
      ∫x:V,Complex.exp (↑(-inner ℝ x k)*Complex.I)•f x:=by
  unfold physicalMomentumTransform
  rw [Real.fourierIntegral_eq',Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right]
  unfold physicalMomentumScale
  have H:(-2*Real.pi*((2*Real.pi)⁻¹*inner ℝ x k))= -inner ℝ x k:=by field_simp [Real.pi_ne_zero]
  rw [H]

theorem physical_momentum_schwartz_sq (f:𝓢(V,ℂ)):
    (∫ k:V,‖physicalMomentumSchwartz f k‖^2)=∫x:V,‖f x‖^2:=by
  let d:=physicalDilationFactor V physicalMomentumScale
  let r:=physicalMomentumScale
  have hr:=physical_momentum_scale_pos
  have hpt(k:V):‖physicalMomentumSchwartz f k‖^2=d^2*‖𝓕 (f:V→ℂ) (r•k)‖^2:=by
    rw [physical_momentum_schwartz_apply,physicalMomentumTransform,norm_smul,mul_pow]
    change ‖d‖^2*_=_
    rw [Real.norm_eq_abs,sq_abs]
  simp_rw [hpt]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (fun k:V=>‖𝓕 (f:V→ℂ) k‖^2) r (hR:=hr.le),
    physical_dilation_factor_sq hr,smul_eq_mul]
  rw [←mul_assoc,mul_inv_cancel₀ (pow_pos hr _).ne',one_mul]
  exact physical_schwartz_fourier_integral_sq f

theorem physical_momentum_schwartz_double_neg (f:𝓢(V,ℂ))(x:V):
    physicalMomentumSchwartz (physicalMomentumSchwartz f) (-x)=f x:=by
  let r:=physicalMomentumScale
  let d:=physicalDilationFactor V r
  have hr:=physical_momentum_scale_pos
  rw [physical_momentum_schwartz_apply]
  unfold physicalMomentumTransform physicalMomentumSchwartz
  -- Pull the constant and dilation through the actual Fourier integral.
  let G:𝓢(V,ℂ):=physicalSchwartzScale r hr ((SchwartzMap.fourierTransformCLE ℂ) f)
  change d•𝓕 (fun y:V=>(d:ℂ) • G y) (r•(-x))=_
  have hF:𝓕 (fun y:V=>(d:ℂ)•G y) (r•(-x))=(d:ℂ)•𝓕 (G:V→ℂ) (r•(-x)):=by
    rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq',←integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    exact smul_comm _ _ _
  rw [hF]
  unfold G
  rw [physical_fourier_scale r hr]
  have hx:r⁻¹•(r•(-x))= -x:=by rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  change _=f x
  rw [hx]
  rw [←Real.fourierIntegralInv_eq_fourierIntegral_neg]
  change d • (d:ℂ) • ((r^Module.finrank ℝ V)⁻¹:ℝ) • 𝓕⁻ (𝓕 (f:V→ℂ)) x=f x
  rw [Continuous.fourier_inversion f.continuous f.integrable ((SchwartzMap.fourierTransformCLE ℂ) f).integrable]
  -- Complex and real scalar factors commute.
  have hd:d^2=r^Module.finrank ℝ V:=physical_dilation_factor_sq hr
  simp only [Complex.real_smul,smul_eq_mul]
  have hcoef:(d:ℂ)*(d:ℂ)*((r^Module.finrank ℝ V)⁻¹:ℝ)=1:=by
    exact_mod_cast (show d*d*(r^Module.finrank ℝ V)⁻¹=1 by rw [←pow_two,hd,mul_inv_cancel₀ (pow_pos hr _).ne'])
  linear_combination hcoef*(f x)

end NeutralFrohlichFock
