import TFIMSchrodingerCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
namespace SignedTFIM
open MeasureTheory
theorem square_integral_le_weighted_square {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (w a : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (iw : Integrable w μ) (ha : Integrable (fun x => w x*a x) μ)
    (h₂ : Integrable (fun x => w x*(a x)^2) μ) (h1 : (∫ x, w x ∂μ) = 1) :
    (∫ x, w x*a x ∂μ)^2 ≤ ∫ x, w x*(a x)^2 ∂μ := by
  let m := ∫ x, w x*a x ∂μ
  have ih : Integrable (fun x => 2*m*(w x*a x)) μ := ha.const_mul _
  have ihw : Integrable (fun x => m^2*w x) μ := iw.const_mul _
  have H : (fun x => w x*(a x-m)^2) =
      (fun x => (w x*(a x)^2 - 2*m*(w x*a x)) + m^2*w x) := by
    funext x
    ring
  have hp : 0 ≤ ∫ x, w x*(a x-m)^2 ∂μ := integral_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
  rw [H] at hp
  change 0 ≤ ∫ x, (((fun x => w x*(a x)^2) - (fun x => 2*m*(w x*a x))) x) +
    (fun x => m^2*w x) x ∂μ at hp
  rw [integral_add (h₂.sub ih) ihw] at hp
  simp only [Pi.sub_apply] at hp
  rw [integral_sub h₂ ih, integral_const_mul, integral_const_mul, h1] at hp
  change m^2 ≤ _
  change 0 ≤ (∫ x, w x*(a x)^2 ∂μ) - 2*m*m + m^2*1 at hp
  nlinarith

#print axioms square_integral_le_weighted_square

open Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
noncomputable def mollifyReal (μ : Measure E) (w a : E → ℝ) (x : E) :=
  ∫ y, w y * a (x-y) ∂μ

theorem mollifyReal_L2_contraction
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure]
    (w a : E → ℝ) (hw : ∀ x, 0 ≤ w x) (wm : Measurable w) (am : Measurable a)
    (iw : Integrable w μ) (ia : Integrable (fun x => (a x)^2) μ)
    (h1 : (∫ x, w x ∂μ) = 1) :
    Integrable (fun x => (mollifyReal μ w a x)^2) μ ∧
      (∫ x, (mollifyReal μ w a x)^2 ∂μ) ≤ ∫ x, (a x)^2 ∂μ := by
  let F := fun x y => w y * (a (x-y))^2
  have hF : Measurable (Function.uncurry F) :=
    (wm.comp measurable_snd).mul ((am.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  have hFm : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    hF.stronglyMeasurable.aestronglyMeasurable
  have hB y : (∫ x, F x y ∂μ) = w y * ∫ x, (a x)^2 ∂μ := by
    unfold F
    rw [integral_const_mul]
    congr 1
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := μ) (fun x => (a x)^2) (-y)
  have ip : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff' hFm).2
    constructor
    · exact Eventually.of_forall (fun y => by
        simpa only [Function.uncurry_apply_pair, F, sub_eq_add_neg] using
          (ia.comp_add_right (-y)).const_mul (w y))
    · have hNorm (x y : E) : ‖(Function.uncurry F) (x,y)‖ = F x y := by
        exact (Real.norm_of_nonneg (mul_nonneg (hw y) (sq_nonneg (a (x-y)))))
      simp_rw [hNorm,hB]
      exact iw.mul_const _
  have hD : ∀ᵐ x ∂μ, (mollifyReal μ w a x)^2 ≤ ∫ y, F x y ∂μ := by
    filter_upwards [ip.prod_right_ae] with x hx
    have hm : Integrable (fun y => w y * a (x-y)) μ := by
      apply (iw.add hx).mono'
      · exact ((wm.mul (am.comp (measurable_const.sub measurable_id))).stronglyMeasurable).aestronglyMeasurable
      · exact Eventually.of_forall (fun y => by
          change ‖w y * a (x-y)‖ ≤ w y + w y * (a (x-y))^2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw y), ← mul_one_add]
          apply mul_le_mul_of_nonneg_left _ (hw y)
          nlinarith [sq_nonneg (|a (x-y)| - 1), sq_abs (a (x-y))])
    exact square_integral_le_weighted_square μ w (fun y => a (x-y)) hw iw hm hx h1
  have hmA : StronglyMeasurable (mollifyReal μ w a) := by
    apply StronglyMeasurable.integral_prod_left
    exact ((wm.comp measurable_fst).mul (am.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable
  have ip' : Integrable (fun x => ∫ y, F x y ∂μ) μ := ip.integral_prod_left
  have iM : Integrable (fun x => (mollifyReal μ w a x)^2) μ :=
    ip'.mono' ((hmA.measurable.pow_const 2).stronglyMeasurable.aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hD)
  refine ⟨iM, (integral_mono_ae iM ip' hD).trans_eq ?_⟩
  rw [integral_integral_swap ip]
  simp_rw [hB]
  rw [integral_mul_const, h1, one_mul]

#print axioms mollifyReal_L2_contraction
end SignedTFIM
