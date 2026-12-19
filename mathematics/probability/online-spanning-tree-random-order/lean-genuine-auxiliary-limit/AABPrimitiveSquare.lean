import AABJumpSquare

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

theorem strict_primitive_square (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (b : ℝ → ℝ) (hb : Integrable b μ) :
    (∫ a,b a ∂μ)^2 =
      2 * ∫ a,(∫ x in Iio a,b x ∂μ) * b a ∂μ := by
  let v (z : ℝ × ℝ) := b z.1 * b z.2
  let L : Set (ℝ × ℝ) := {z | z.2 < z.1}
  let U : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let l := L.indicator v
  let r := U.indicator v
  have hL : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hv : Integrable v (μ.prod μ) := hb.mul_prod hb
  have hl : Integrable l (μ.prod μ) := hv.indicator hL
  have hr : Integrable r (μ.prod μ) := hv.indicator hU
  have ht : (∫ z,v z ∂μ.prod μ) = (∫ z,l z ∂μ.prod μ) + (∫ z,r z ∂μ.prod μ) := by
    rw [← integral_add hl hr]
    apply integral_congr_ae
    have hnd : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · refine ae_of_all μ fun x => ?_
        simp [ae_iff]
      · skip
        have he : {z : ℝ × ℝ | z.1 ≠ z.2} = L ∪ U := by
          ext z
          simpa [L,U,Set.mem_union,or_comm] using (ne_iff_lt_or_gt : z.1 ≠ z.2 ↔ z.1 < z.2 ∨ z.1 > z.2)
        rw [he]
        exact hL.union hU
    filter_upwards [hnd] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · simp [l,r,L,U,h,not_lt_of_ge h.le]
    · simp [l,r,L,U,h,not_lt_of_ge h.le]
  have hs : (∫ z,r z ∂μ.prod μ) = ∫ z,l z ∂μ.prod μ := by
    rw [← integral_prod_swap]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases h : z.2 < z.1 <;> simp [r,l,L,U,v,h,mul_comm]
  have he : (∫ z,l z ∂μ.prod μ) = ∫ a,(∫ x in Iio a,b x ∂μ)*b a ∂μ := by
    rw [integral_prod _ hl]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    have h : (fun x => l (a,x)) = (Iio a).indicator (fun x => b x * b a) := by
      funext x
      by_cases hh : x < a <;> simp [l,L,v,hh,mul_comm]
    change (∫ x,l (a,x) ∂μ) = _
    rw [h,integral_indicator measurableSet_Iio,integral_mul_const]
  rw [show (∫ a,b a ∂μ)^2 = (∫ z,v z ∂μ.prod μ) by
    unfold v
    rw [integral_prod_mul,pow_two],ht,hs,he]
  ring

#print axioms strict_primitive_square
end AABFluid
