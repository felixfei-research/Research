import IwaniecActualEuclideanFourierPairing
import Mathlib.Analysis.Distribution.FourierSchwartz
noncomputable section
open MeasureTheory Complex Real
open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem actual_fourier_schwartz_parseval (f g : 𝓢(V,ℂ)) :
    (∫ x, (𝓕 f x) * conj (𝓕 g x)) = ∫ x, f x * conj (g x) :=
  actual_fourier_integrable_parseval f g f.integrable g.integrable g.continuous
    (SchwartzMap.fourierTransformCLM ℂ g).integrable

#print axioms IwaniecMartin.actual_fourier_schwartz_parseval
end IwaniecMartin
