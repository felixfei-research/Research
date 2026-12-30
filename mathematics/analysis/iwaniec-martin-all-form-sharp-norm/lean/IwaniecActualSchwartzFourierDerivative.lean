import IwaniecActualSchwartzFourierIsometry
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem actual_fourier_schwartz_partial (f : 𝓢(V,E)) (a ξ : V) :
    𝓕 (SchwartzMap.pderivCLM ℂ a f) ξ =
      ((2*↑Real.pi*Complex.I)*↑(inner ℝ ξ a):ℂ) • 𝓕 f ξ := by
  have hI : Integrable (fderiv ℝ f) := (SchwartzMap.fderivCLM ℂ f).integrable
  have h := Real.fourierIntegral_fderiv f.integrable f.differentiable hI
  have hh := congrArg (fun F : V→(V→L[ℝ]E)=>F ξ a) h
  change (𝓕 (fderiv ℝ f) ξ) a = VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 f) ξ a at hh
  rw [Real.fourierIntegral_continuousLinearMap_apply hI] at hh
  change 𝓕 (SchwartzMap.pderivCLM ℂ a f) ξ = _ at hh
  rw [hh, VectorFourier.fourierSMulRight_apply]
  simp only [ContinuousLinearMap.neg_apply,innerSL_apply,neg_smul,smul_neg,neg_neg]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),← mul_smul]
  rfl

theorem actual_fourier_schwartz_second_partial (f : 𝓢(V,E)) (a b ξ : V) :
    𝓕 (SchwartzMap.pderivCLM ℂ a (SchwartzMap.pderivCLM ℂ b f)) ξ =
      (- (4*↑Real.pi^2) * ↑(inner ℝ ξ a) * ↑(inner ℝ ξ b):ℂ) • 𝓕 f ξ := by
  rw [actual_fourier_schwartz_partial,actual_fourier_schwartz_partial,← mul_smul]
  congr 1
  ring_nf
  simp [Complex.I_sq]

#print axioms IwaniecMartin.actual_fourier_schwartz_partial
#print axioms IwaniecMartin.actual_fourier_schwartz_second_partial
end IwaniecMartin
