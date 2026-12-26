import NativeFockR182
noncomputable section
set_option maxHeartbeats 1500000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

theorem physical_schwartz_translate_temperate (a:V):Function.HasTemperateGrowth (fun x:V=>x+a):=by
  apply Function.HasTemperateGrowth.of_fderiv (k:=1) (C:=1+‖a‖)
  · have H:fderiv ℝ (fun x:V=>x+a)=(fun _=>ContinuousLinearMap.id ℝ V):=by
      funext x
      rw [fderiv_add_const]
      exact fderiv_id
    rw [H]
    exact Function.HasTemperateGrowth.const _
  · exact differentiable_id.add_const _
  · intro x
    rw [pow_one]
    have H:=norm_add_le x a
    nlinarith [norm_nonneg x,norm_nonneg a,mul_nonneg (norm_nonneg a) (norm_nonneg x)]

def physicalSchwartzTranslate (a:V)(f:𝓢(V,ℂ)):𝓢(V,ℂ):=
  SchwartzMap.compCLM ℂ (physical_schwartz_translate_temperate a)
    (by
      refine ⟨1,1+‖a‖,?_⟩
      intro x
      rw [pow_one]
      have H:‖x‖≤‖x+a‖+‖a‖:=by simpa only [add_sub_cancel_right] using norm_sub_le (x+a) a
      nlinarith [norm_nonneg (x+a),norm_nonneg a,mul_nonneg (norm_nonneg a) (norm_nonneg (x+a))]) f

theorem physical_schwartz_translate_apply (a:V)(f:𝓢(V,ℂ))(x:V):
    physicalSchwartzTranslate a f x=f (x+a):=rfl

theorem physical_fourier_translate (f:V→ℂ)(a w:V):
    𝓕 (fun x=>f (x+a)) w=
      Complex.exp (↑(2*Real.pi*inner ℝ a w)*Complex.I) • 𝓕 f w:=by
  have H:=congrFun (VectorFourier.fourierIntegral_comp_add_right (e:=Real.fourierChar) (μ:=(volume:Measure V)) (L:=innerₗ V) f a) w
  simpa only [Real.fourierIntegral_eq,Function.comp_def,VectorFourier.fourierIntegral,innerₗ_apply,Circle.smul_def,Real.fourierChar_apply] using H

def physicalSchwartzPhase (a:V)(f:𝓢(V,ℂ)):𝓢(V,ℂ):=
  (SchwartzMap.fourierTransformCLE ℂ).symm (physicalSchwartzTranslate a ((SchwartzMap.fourierTransformCLE ℂ) f))

theorem physical_schwartz_phase_transform (a:V)(f:𝓢(V,ℂ))(x:V):
    𝓕 (physicalSchwartzPhase a f:V→ℂ) x=𝓕 (f:V→ℂ) (x+a):=by
  change ((SchwartzMap.fourierTransformCLE ℂ) (physicalSchwartzPhase a f)) x=_
  unfold physicalSchwartzPhase
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem physical_schwartz_phase_apply (a:V)(f:𝓢(V,ℂ))(k:V):
    physicalSchwartzPhase a f k=Complex.exp (↑(-2*Real.pi*inner ℝ a k)*Complex.I)•f k:=by
  let F:=SchwartzMap.fourierTransformCLE ℂ f
  unfold physicalSchwartzPhase
  change (SchwartzMap.fourierTransformCLE ℂ).symm (physicalSchwartzTranslate a F) k=_
  rw [show ((SchwartzMap.fourierTransformCLE ℂ).symm (physicalSchwartzTranslate a F):V→ℂ)=
    𝓕⁻ (physicalSchwartzTranslate a F:V→ℂ) from SchwartzMap.fourierTransformCLE_symm_apply ℂ _,
    Real.fourierIntegralInv_eq_fourierIntegral_neg]
  rw [show (physicalSchwartzTranslate a F:V→ℂ)=(fun x=>F (x+a)) from rfl,physical_fourier_translate]
  rw [inner_neg_right]
  have H:𝓕 (F:V→ℂ) (-k)=f k:=by
    rw [←Real.fourierIntegralInv_eq_fourierIntegral_neg]
    rw [←SchwartzMap.fourierTransformCLE_symm_apply ℂ F]
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [H]
  congr 2
  push_cast
  ring

end NeutralFrohlichFock
