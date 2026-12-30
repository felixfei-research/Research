import IwaniecActualSchwartzCoordinatePotential
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform
namespace IwaniecMartin
variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def actualSchwartzLinearImage (L : E→L[ℂ]F) (f : 𝓢(V,E)) : 𝓢(V,F) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ F) (Function.HasTemperateGrowth.const L) f

@[simp] theorem actual_schwartz_linear_image_apply (L : E→L[ℂ]F) (f : 𝓢(V,E)) (x : V) :
    actualSchwartzLinearImage L f x=L (f x) := rfl

theorem actual_fourier_schwartz_linear_image (L : E→L[ℂ]F) (f : 𝓢(V,E)) (ξ : V) :
    𝓕 (actualSchwartzLinearImage L f) ξ=L (𝓕 f ξ) := by
  rw [Real.fourierIntegral_eq,Real.fourierIntegral_eq]
  have hI : Integrable (fun x=>𝐞 (-inner ℝ x ξ) • f x) := (Real.fourierIntegral_convergent_iff ξ).2 f.integrable
  rw [← L.integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards [] with x
  change (𝐞 (-inner ℝ x ξ)) • L (f x)=L ((𝐞 (-inner ℝ x ξ)) • f x)
  simp only [Circle.smul_def,map_smul]

#print axioms IwaniecMartin.actualSchwartzLinearImage
#print axioms IwaniecMartin.actual_schwartz_linear_image_apply
#print axioms IwaniecMartin.actual_fourier_schwartz_linear_image
end IwaniecMartin
