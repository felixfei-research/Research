import AABPrimitiveSquare

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem primitive_split_atomless (μ : Measure ℝ) [NoAtoms μ] (b : ℝ → ℝ)
    (hb : Integrable b μ) (t : ℝ) :
    (∫ a,b a ∂μ) = (∫ a in Iio t,b a ∂μ) + ∫ a in Ioi t,b a ∂μ := by
  rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
    ← integral_add (hb.indicator measurableSet_Iio) (hb.indicator measurableSet_Ioi)]
  apply integral_congr_ae
  have hn : ∀ᵐ a ∂μ, a ≠ t := by simp [ae_iff]
  filter_upwards [hn] with a ha
  rcases lt_or_gt_of_ne ha with h | h
  · simp [h,not_lt_of_ge h.le]
  · simp [h,not_lt_of_ge h.le]

def strictPrimitive (μ : Measure ℝ) (b : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in Iio a,b x ∂μ

theorem jump_primitive_cross (μ : Measure ℝ) [NoAtoms μ]
    (b : ℝ → ℝ) (hb : Integrable b μ) (T X : E → ℝ) :
    (∑ e,X e) * (∫ a,b a ∂μ) =
      (∑ e,strictPrimitive μ b (T e) * X e) + ∫ a,beforeJumpSum T X a * b a ∂μ := by
  have hl (e : E) : Integrable (fun a => if T e < a then X e * b a else 0) μ :=
    (hb.const_mul (X e)).indicator measurableSet_Ioi
  have hB : (∫ a,beforeJumpSum T X a * b a ∂μ) =
      ∑ e, X e * (∫ a in Ioi (T e), b a ∂μ) := by
    have he (a : ℝ) : beforeJumpSum T X a * b a =
        ∑ e, if T e < a then X e * b a else 0 := by
      unfold beforeJumpSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    simp only [he,integral_finset_sum _ (fun i _ => hl i)]
    apply Finset.sum_congr rfl
    intro e _
    have hh : (fun a => if T e < a then X e * b a else 0) =
        (Ioi (T e)).indicator (fun a => X e * b a) := rfl
    rw [hh,integral_indicator measurableSet_Ioi,integral_const_mul]
  rw [hB,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [primitive_split_atomless μ b hb (T e),strictPrimitive]
  ring

theorem actual_path_compensated_square (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (b : ℝ → ℝ) (hb : Integrable b μ) (T X : E → ℝ) (hT : Function.Injective T) :
    ((∑ e,X e) - (∫ a,b a ∂μ))^2 =
      (∑ e,(X e)^2) + 2 * (∑ e,(beforeJumpSum T X (T e) - strictPrimitive μ b (T e)) * X e) -
        2 * ∫ a,(beforeJumpSum T X a - strictPrimitive μ b a) * b a ∂μ := by
  have h1 := finite_strict_order_jump_square T X hT
  have h2 := strict_primitive_square μ b hb
  have h3 := jump_primitive_cross μ b hb T X
  have i1 : Integrable (fun a => beforeJumpSum T X a * b a) μ := by
    have he (a : ℝ) :
        beforeJumpSum T X a * b a = ∑ e, (Ioi (T e)).indicator (fun a => X e * b a) a := by
      unfold beforeJumpSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hh : T e < a <;> simp [hh]
    simp_rw [he]
    exact integrable_finset_sum _ (fun e _ => (hb.const_mul (X e)).indicator measurableSet_Ioi)
  have i2 : Integrable (fun a => strictPrimitive μ b a * b a) μ := by
    let v (z : ℝ × ℝ) := b z.1 * b z.2
    let L : Set (ℝ × ℝ) := {z | z.2 < z.1}
    have hL : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
    have hv : Integrable v (μ.prod μ) := hb.mul_prod hb
    have hl := (hv.indicator hL).integral_prod_left
    refine hl.congr (ae_of_all μ (fun a => ?_))
    have h : (fun x => L.indicator v (a,x)) = (Iio a).indicator (fun x => b x * b a) := by
      funext x
      by_cases hh : x < a <;> simp [L,v,hh,mul_comm]
    change (∫ x,L.indicator v (a,x) ∂μ) = _
    rw [h,integral_indicator measurableSet_Iio,integral_mul_const]
    rfl
  have he : (∫ a,(beforeJumpSum T X a - strictPrimitive μ b a) * b a ∂μ) =
      (∫ a,beforeJumpSum T X a * b a ∂μ) - ∫ a,strictPrimitive μ b a * b a ∂μ := by
    simp_rw [sub_mul]
    exact integral_sub i1 i2
  rw [he]
  simp only [sub_mul,Finset.sum_sub_distrib]
  change _ = _ + _ - 2 * ((∫ a,beforeJumpSum T X a * b a ∂μ) -
      ∫ a,(∫ x in Iio a,b x ∂μ) * b a ∂μ)
  linear_combination h1 + h2 - 2*h3

#print axioms actual_path_compensated_square
end AABFluid
