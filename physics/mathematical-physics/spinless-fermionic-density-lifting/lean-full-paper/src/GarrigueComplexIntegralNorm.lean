import GarrigueComplexCellProjection

noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory
namespace GarrigueFull
variable {X I:Type*} [MeasurableSpace X] [Fintype I] {μ:Measure X}

theorem complex_integral_re_im_sq_add (f:X→ℂ) (hf:MemLp f 2 μ) :
    (∫ x,(f x).re^2 ∂μ)+(∫ x,(f x).im^2 ∂μ)=∫ x,‖f x‖^2 ∂μ := by
  have hr := hf.continuousLinearMap_comp Complex.reCLM
  have hi := hf.continuousLinearMap_comp Complex.imCLM
  have hrI : Integrable (fun x=>(f x).re^2) μ := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mp hr
  have hiI : Integrable (fun x=>(f x).im^2) μ := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  rw [←integral_add hrI hiI]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x=>by change (f x).re^2+(f x).im^2=‖f x‖^2; rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring

theorem complex_sum_integral_re_im_sq_add (f:I→X→ℂ) (hf:∀ i,MemLp (f i) 2 μ) :
    (∑ i,∫ x,(f i x).re^2 ∂μ)+(∑ i,∫ x,(f i x).im^2 ∂μ)=∑ i,∫ x,‖f i x‖^2 ∂μ := by
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>complex_integral_re_im_sq_add (f i) (hf i)

#print axioms complex_integral_re_im_sq_add
#print axioms complex_sum_integral_re_im_sq_add
end GarrigueFull
