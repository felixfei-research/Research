import LuRowlettActualKernelExponential
import Mathlib.MeasureTheory.Integral.Prod
open Set Real MeasureTheory ENNReal Filter
noncomputable section
namespace LuRowlettLogPotential

abbrev annulusMeasure : Measure ℂ := volume.restrict annulus
def kernelPotential (μ:Measure ℂ) (w:ℂ) := ∫ η,nearKernel w η ∂μ

theorem nearKernelExpProdIntegrable (μ:Measure ℂ) [IsFiniteMeasure μ]
    (hμ:∀ᵐ η ∂μ,η∈etaBall) (α:ℝ) (hα:0≤α) (hα1:α≤1) :
    Integrable (fun p : ℂ × ℂ => Real.exp (α*|nearKernel p.1 p.2|)) (annulusMeasure.prod μ) := by
  refine ⟨(nearKernelExpMeasurable α).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  have h := lintegral_prod_symm (μ:=annulusMeasure) (ν:=μ) (fun p : ℂ × ℂ => ENNReal.ofReal (Real.exp (α*|nearKernel p.1 p.2|))) ((measurable_ofReal.comp (nearKernelExpMeasurable α)).aemeasurable)
  rw [h]
  have hle : (∫⁻ η,∫⁻ w,ENNReal.ofReal (Real.exp (α*|nearKernel w η|)) ∂annulusMeasure ∂μ) ≤
      ∫⁻ η,(4:ENNReal)*majorantIntegral ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hμ] with η hη
    exact nearKernelExpLIntegral α hα hα1 η hη
  apply lt_of_le_of_lt hle
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) majorantIntegralFinite) (measure_lt_top μ univ)

theorem nearKernelProdIntegrable (μ:Measure ℂ) [IsFiniteMeasure μ]
    (hμ:∀ᵐ η ∂μ,η∈etaBall) : Integrable (fun p : ℂ × ℂ => nearKernel p.1 p.2) (annulusMeasure.prod μ) := by
  apply (nearKernelExpProdIntegrable μ hμ 1 (by norm_num) le_rfl).mono' nearKernelMeasurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  change ‖nearKernel p.1 p.2‖≤Real.exp (1*|nearKernel p.1 p.2|)
  rw [Real.norm_eq_abs,one_mul]
  linarith only [Real.add_one_le_exp |nearKernel p.1 p.2|]

theorem nearKernelAbsProdBound (μ:Measure ℂ) [IsFiniteMeasure μ] (hμ:∀ᵐ η ∂μ,η∈etaBall) :
    (∫ p : ℂ × ℂ,|nearKernel p.1 p.2| ∂annulusMeasure.prod μ)≤kernelIntegralBound*μ.real univ := by
  have hi:Integrable (fun p : ℂ × ℂ => |nearKernel p.1 p.2|) (annulusMeasure.prod μ):=(nearKernelProdIntegrable μ hμ).abs
  have h := integral_prod_symm (μ:=annulusMeasure) (ν:=μ) (f:=fun p : ℂ × ℂ => |nearKernel p.1 p.2|) hi
  rw [h]
  calc
    _ ≤ ∫ η,kernelIntegralBound ∂μ := by
      apply integral_mono_ae hi.integral_prod_right (integrable_const _)
      filter_upwards [hμ] with η hη
      exact nearKernelAbsIntegralBound η hη
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

theorem kernelPotentialIntegrable (μ:Measure ℂ) [IsFiniteMeasure μ] (hμ:∀ᵐ η ∂μ,η∈etaBall) :
    IntegrableOn (kernelPotential μ) annulus volume := (nearKernelProdIntegrable μ hμ).integral_prod_left

theorem kernelPotentialAbsIntegralBound (μ:Measure ℂ) [IsFiniteMeasure μ] (hμ:∀ᵐ η ∂μ,η∈etaBall) :
    (∫ w in annulus,|kernelPotential μ w|)≤kernelIntegralBound*μ.real univ := by
  have hi:Integrable (fun p : ℂ × ℂ => |nearKernel p.1 p.2|) (annulusMeasure.prod μ):=(nearKernelProdIntegrable μ hμ).abs
  calc
    _ ≤ ∫ w,∫ η,|nearKernel w η| ∂μ ∂annulusMeasure := by
      apply integral_mono_ae (kernelPotentialIntegrable μ hμ).abs hi.integral_prod_left
      apply Filter.Eventually.of_forall
      intro w
      simpa [kernelPotential,Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (fun η=>nearKernel w η)
    _ = ∫ p : ℂ × ℂ,|nearKernel p.1 p.2| ∂annulusMeasure.prod μ := (integral_prod _ hi).symm
    _ ≤ _ := nearKernelAbsProdBound μ hμ

#print axioms nearKernelExpProdIntegrable
#print axioms nearKernelProdIntegrable
#print axioms kernelPotentialAbsIntegralBound
end LuRowlettLogPotential
