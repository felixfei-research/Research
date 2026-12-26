import NativeFockR183
import NativeFockR184
noncomputable section
set_option maxHeartbeats 2200000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

def physicalCoulombConstant:ℝ:=(Real.pi*Real.sqrt Real.pi)⁻¹
def physicalMomentumCoulombConstant:ℝ:=(Real.sqrt 2*Real.pi)⁻¹

def physicalFrequencyCoulombKernel (a k:PhysSpace):ℂ:=
  (physicalRieszWeight 1 k:ℂ)*Complex.exp (↑(-2*Real.pi*inner ℝ a k)*Complex.I)

def physicalMomentumCoulombKernel (a k:PhysSpace):ℂ:=
  (physicalMomentumCoulombConstant*physicalRieszWeight 1 k:ℝ) * Complex.exp (↑(-inner ℝ a k)*Complex.I)

theorem physical_inverse_square_shifted_distribution (a:PhysSpace)(f:𝓢(PhysSpace,ℂ)):
    (∫x:PhysSpace,physicalRieszWeight 2 (x-a)•𝓕 (f:PhysSpace→ℂ) x)=
      Real.pi • ∫k:PhysSpace,physicalFrequencyCoulombKernel a k*f k:=by
  let F:=fun x:PhysSpace=>physicalRieszWeight 2 (x-a)•𝓕 (f:PhysSpace→ℂ) x
  have H:= (integral_add_right_eq_self (μ:=volume) F a).symm
  change (∫x,F x)=(∫x,F (x+a)) at H
  rw [H]
  simp only [F,add_sub_cancel_right]
  simp_rw [←physical_schwartz_phase_transform a f]
  rw [physical_inverse_square_fourier_distribution]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [physical_schwartz_phase_apply]
  unfold physicalFrequencyCoulombKernel
  simp only [Complex.real_smul,smul_eq_mul]
  ring

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

def physicalSchwartzScale (r:ℝ)(hr:0<r)(f:𝓢(V,ℂ)):𝓢(V,ℂ):=
  SchwartzMap.compCLM ℂ ((r • ContinuousLinearMap.id ℝ V).hasTemperateGrowth)
    (by
      refine ⟨1,r⁻¹,?_⟩
      intro x
      change ‖x‖≤r⁻¹*(1+‖r•x‖)^1
      rw [pow_one,norm_smul,Real.norm_of_nonneg hr.le,mul_add,←mul_assoc]
      rw [inv_mul_cancel₀ hr.ne',one_mul]
      exact le_add_of_nonneg_left (by positivity)) f

theorem physical_schwartz_scale_apply (r:ℝ)(hr:0<r)(f:𝓢(V,ℂ))(x:V):
    physicalSchwartzScale r hr f x=f (r•x):=rfl

theorem physical_fourier_scale (r:ℝ)(hr:0<r)(f:𝓢(V,ℂ))(k:V):
    𝓕 (physicalSchwartzScale r hr f:V→ℂ) k=
      (r^Module.finrank ℝ V)⁻¹•𝓕 (f:V→ℂ) (r⁻¹•k):=by
  let G:=fun y:V=>Complex.exp (↑(-2*Real.pi*inner ℝ y (r⁻¹•k))*Complex.I)•f y
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure V) G r (hR:=hr.le)
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  change _=(r^Module.finrank ℝ V)⁻¹ • ∫y,G y
  rw [←H]
  apply integral_congr_ae
  filter_upwards with y
  rw [physical_schwartz_scale_apply]
  unfold G
  rw [real_inner_smul_left,real_inner_smul_right]
  rw [←mul_assoc r r⁻¹,mul_inv_cancel₀ hr.ne',one_mul]

def physicalOneMomentumTransform (f:PhysSpace→ℂ)(k:PhysSpace):ℂ:=
  physicalDilationFactor PhysSpace physicalMomentumScale • 𝓕 f (physicalMomentumScale•k)

theorem physical_one_momentum_phase (f:PhysSpace→ℂ)(k:PhysSpace):
    physicalOneMomentumTransform f k=(physicalDilationFactor PhysSpace physicalMomentumScale:ℂ)•
      ∫x:PhysSpace,Complex.exp (↑(-inner ℝ x k)*Complex.I)•f x:=by
  unfold physicalOneMomentumTransform
  rw [Real.fourierIntegral_eq',Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right]
  unfold physicalMomentumScale
  have H:(-2*Real.pi*((2*Real.pi)⁻¹*inner ℝ x k))= -inner ℝ x k:=by field_simp [Real.pi_ne_zero]
  rw [H]

theorem physical_momentum_coulomb_constant_exact:
    (physicalDilationFactor PhysSpace physicalMomentumScale)*(2*Real.pi)*physicalCoulombConstant*Real.pi=
      physicalMomentumCoulombConstant:=by
  have hD:=physical_dilation_factor_sq (V:=PhysSpace) physical_momentum_scale_pos
  have hdim:Module.finrank ℝ PhysSpace=3:=by simp [PhysSpace]
  rw [hdim] at hD
  apply (sq_eq_sq₀ (by unfold physicalDilationFactor physicalCoulombConstant;positivity)
    (by unfold physicalMomentumCoulombConstant;positivity)).mp
  unfold physicalCoulombConstant physicalMomentumCoulombConstant
  rw [mul_pow,mul_pow,mul_pow,hD]
  unfold physicalMomentumScale
  simp only [inv_pow,mul_pow,Real.sq_sqrt (by positivity:0≤Real.pi),Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  field_simp [Real.pi_ne_zero]

/-- Exact normalized momentum-space Coulomb field kernel, including the
center phase and coefficient 1/(sqrt(2) π), checked as a distribution
against arbitrary 3D Schwartz functions. -/
theorem physical_coulomb_momentum_distribution (a:PhysSpace)(f:𝓢(PhysSpace,ℂ)):
    (∫x:PhysSpace,physicalCoulombField a x • physicalOneMomentumTransform f x)=
      ∫k:PhysSpace,physicalMomentumCoulombKernel a k*f k:=by
  let c:ℝ:=2*Real.pi
  have hc:0<c:=by dsimp [c];positivity
  let h:=physicalSchwartzScale c hc f
  let d:=physicalDilationFactor PhysSpace physicalMomentumScale
  have hdim:Module.finrank ℝ PhysSpace=3:=by simp [PhysSpace]
  have hF(x:PhysSpace):physicalOneMomentumTransform f x=(d*c^3)•𝓕 (h:PhysSpace→ℂ) x:=by
    have H:=physical_fourier_scale c hc f x
    rw [hdim] at H
    unfold physicalOneMomentumTransform
    change d•𝓕 (f:PhysSpace→ℂ) (c⁻¹•x)=_
    rw [H,smul_smul]
    rw [mul_assoc,mul_inv_cancel₀ (pow_pos hc 3).ne',mul_one]
  have hL:(∫x:PhysSpace,physicalCoulombField a x•physicalOneMomentumTransform f x)=
      (physicalCoulombConstant*(d*c^3))•∫x:PhysSpace,physicalRieszWeight 2 (x-a)•𝓕 (h:PhysSpace→ℂ) x:=by
    rw [←integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hF]
    change ((physicalCoulombConstant*physicalRieszWeight 2 (x-a)):ℝ)•((d*c^3)•𝓕 (h:PhysSpace→ℂ) x)=_
    rw [smul_smul,smul_smul,show physicalCoulombConstant*physicalRieszWeight 2 (x-a)*(d*c^3)=physicalCoulombConstant*(d*c^3)*physicalRieszWeight 2 (x-a) by ring]
  rw [hL,physical_inverse_square_shifted_distribution]
  have hK(k:PhysSpace):physicalFrequencyCoulombKernel a k*h k=
      (c:ℂ) * ((physicalRieszWeight 1 (c•k):ℂ)*Complex.exp (↑(-inner ℝ a (c•k))*Complex.I)*f (c•k)):=by
    unfold physicalFrequencyCoulombKernel
    rw [physical_schwartz_scale_apply]
    have hW:physicalRieszWeight 1 k=c*physicalRieszWeight 1 (c•k):=by
      unfold physicalRieszWeight
      rw [pow_one,pow_one,norm_smul,Real.norm_of_nonneg hc.le,mul_inv,←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
    rw [hW,Complex.ofReal_mul,real_inner_smul_right]
    have hP:-(c*inner ℝ a k)= -2*Real.pi*inner ℝ a k:=by dsimp [c];ring
    rw [hP]
    ring
  simp_rw [hK]
  let W:=fun k:PhysSpace=>(physicalRieszWeight 1 k:ℂ)*Complex.exp (↑(-inner ℝ a k)*Complex.I)*f k
  have hInt:(∫k:PhysSpace,(c:ℂ)*W (c•k))=(c*(c^3)⁻¹)•∫k:PhysSpace,W k:=by
    change (∫k:PhysSpace,c•W (c•k))=_
    rw [integral_smul,Measure.integral_comp_smul_of_nonneg volume W c (hR:=hc.le),hdim,smul_smul]
  change (physicalCoulombConstant*(d*c^3)) • (Real.pi • (∫k:PhysSpace,(c:ℂ)*W (c•k)))=_
  rw [hInt,smul_smul,smul_smul]
  have H:physicalCoulombConstant*(d*c^3)*Real.pi*(c*(c^3)⁻¹)=physicalMomentumCoulombConstant:=by
    calc
      _=d*c*physicalCoulombConstant*Real.pi:=by field_simp [hc.ne']
      _=_:=physical_momentum_coulomb_constant_exact
  -- combine the scalar factors in the exact order produced by associativity.
  rw [H]
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with k
  unfold W physicalMomentumCoulombKernel
  rw [Complex.real_smul,Complex.ofReal_mul]
  ring

end NeutralFrohlichFock
