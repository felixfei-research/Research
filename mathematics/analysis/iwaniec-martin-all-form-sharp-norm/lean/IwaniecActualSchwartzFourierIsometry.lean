import IwaniecActualFourierNormSquare
import Mathlib.Analysis.Distribution.FourierSchwartz
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Complex Real
open scoped FourierTransform SchwartzMap InnerProductSpace ComplexConjugate
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ ι

theorem actual_schwartz_L2_norm_square (f : 𝓢(V,E)) :
    ‖f.toLp 2 (volume : Measure V)‖^2 = ∫ x,‖f x‖^2 := by
  apply Complex.ofReal_injective
  calc
    ((‖f.toLp 2 (volume : Measure V)‖^2:ℝ):ℂ) = ⟪f.toLp 2 (volume : Measure V), f.toLp 2 (volume : Measure V)⟫_ℂ :=
      by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f.toLp 2 (volume : Measure V))).symm
    _ = ∫ x, ⟪f x, f x⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx]
    _ = ∫ x, ((‖f x‖^2:ℝ):ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = ((∫ x, ‖f x‖^2:ℝ):ℂ) := integral_complex_ofReal

theorem actual_schwartz_fourier_L2_norm (f : 𝓢(V,E)) :
    ‖(SchwartzMap.fourierTransformCLM ℂ f).toLp 2 (volume : Measure V)‖=‖f.toLp 2 (volume : Measure V)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actual_schwartz_L2_norm_square,actual_schwartz_L2_norm_square]
  exact actual_fourier_vector_norm_square f f.integrable f.continuous
    (SchwartzMap.fourierTransformCLM ℂ f).integrable (f.memLp 2 volume)
    ((SchwartzMap.fourierTransformCLM ℂ f).memLp 2 volume)

#print axioms IwaniecMartin.actual_schwartz_L2_norm_square
#print axioms IwaniecMartin.actual_schwartz_fourier_L2_norm
end IwaniecMartin
