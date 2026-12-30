import IwaniecActualSchwartzFourierDerivative
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem actual_schwartz_mixed_partial (f : 𝓢(V,E)) (a b : V) :
    SchwartzMap.pderivCLM ℂ a (SchwartzMap.pderivCLM ℂ b f)=
      SchwartzMap.pderivCLM ℂ b (SchwartzMap.pderivCLM ℂ a f) := by
  apply (SchwartzMap.fourierTransformCLE ℂ).injective
  ext ξ
  change 𝓕 (SchwartzMap.pderivCLM ℂ a (SchwartzMap.pderivCLM ℂ b f)) ξ =
    𝓕 (SchwartzMap.pderivCLM ℂ b (SchwartzMap.pderivCLM ℂ a f)) ξ
  rw [actual_fourier_schwartz_second_partial,actual_fourier_schwartz_second_partial]
  congr 1
  ring

#print axioms IwaniecMartin.actual_schwartz_mixed_partial
end IwaniecMartin
