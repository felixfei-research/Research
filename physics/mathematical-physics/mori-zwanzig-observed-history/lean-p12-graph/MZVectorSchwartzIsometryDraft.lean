import MZLineParsevalDraft
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal
noncomputable section
namespace MZVectorLine

variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℂ I

theorem fourier_coord (f : ℝ→E) (hf : Integrable f) (i : I) (y : ℝ) :
    𝓕 (fun t => (f t) i) y = (𝓕 f y) i := by
  let P : E→L[ℂ] ℂ := EuclideanSpace.proj i
  change 𝓕 (fun t => P (f t)) y=P (𝓕 f y)
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  have hi : Integrable (fun t => Complex.exp (↑(-2*Real.pi*inner ℝ t y)*Complex.I) • f t) := by
    apply hf.norm.mono'
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
    · filter_upwards [] with t
      rw [norm_smul,Complex.norm_exp]
      simp
  rw [← P.integral_comp_comm hi]
  simp [map_smul]

theorem schwartz_vector_parseval (f : 𝓢(ℝ,E)) :
    (∫ x, ‖f x‖ ^ 2) = ∫ y, ‖(SchwartzMap.fourierTransformCLM ℂ f) y‖ ^ 2 := by
  let g := SchwartzMap.fourierTransformCLM ℂ f
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hc (k : 𝓢(ℝ,E)) (i : I) : Integrable (fun x : ℝ => ‖k x i‖^2) :=
    (memLp_two_iff_integrable_sq_norm ((k.memLp 2 volume).eval_piLp i).aestronglyMeasurable).mp
      ((k.memLp 2 volume).eval_piLp i)
  rw [integral_finset_sum Finset.univ (fun i _ => hc f i),integral_finset_sum Finset.univ (fun i _ => hc g i)]
  apply Finset.sum_congr rfl
  intro i _
  have hFi : Integrable (𝓕 (fun x : ℝ => f x i)) := by
    have he : 𝓕 (fun x : ℝ => f x i) = fun y => g y i := funext (fourier_coord f f.integrable i)
    rw [he]
    exact g.integrable.eval_piLp i
  have hfc : Continuous (fun x : ℝ => f x i) := (EuclideanSpace.proj i).continuous.comp f.continuous
  simpa only [fourier_coord f f.integrable i] using
    MZLine.parseval_sq_integrable (fun x : ℝ => f x i) (f.integrable.eval_piLp i) hFi hfc

theorem schwartz_L2_norm (f : 𝓢(ℝ,E)) :
    ‖(SchwartzMap.fourierTransformCLM ℂ f).toLp 2 (volume : Measure ℝ)‖ =
      ‖f.toLp 2 (volume : Measure ℝ)‖ := by
  let g : 𝓢(ℝ,E) := SchwartzMap.fourierTransformCLM ℂ f
  change ‖g.toLp 2 (volume : Measure ℝ)‖ = ‖f.toLp 2 (volume : Measure ℝ)‖
  have hnorm (k : 𝓢(ℝ,E)) :
      ‖k.toLp 2 (volume : Measure ℝ)‖ = (∫ x : ℝ, ‖k x‖^2) ^ (1/(2:ℝ)) := by
    rw [SchwartzMap.norm_toLp, (k.memLp 2 (volume : Measure ℝ)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by simp)]
    norm_num [Real.rpow_natCast]
    positivity
  rw [hnorm,hnorm]
  exact congrArg (fun n : ℝ => n^(1/(2:ℝ))) (schwartz_vector_parseval f).symm

#print axioms schwartz_L2_norm
end MZVectorLine
