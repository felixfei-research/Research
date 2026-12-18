import EndoTubeLimit
import EndoInnerLoss
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal
theorem real_rect_tube_area (x y w h ε : ℝ) (hw : 0≤w) (hh : 0≤h)
    (he : 0<ε) :
    (volume (innerTube (openRect x y w h) ε)).toReal =
      w*h-max (w-2*ε) 0 * max (h-2*ε) 0 := by
  have hU : volume (openRect x y w h) = ENNReal.ofReal w * ENNReal.ofReal h := by
    simp [openRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  have hmeas : MeasurableSet (innerTube (openRect x y w h) ε) := by
    rw [open_rect_inner_tube_eq]
    exact (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
      (measurableSet_lt (show Measurable (innerDepth x y w h) by unfold innerDepth; fun_prop) measurable_const)
  have hsub : innerTube (openRect x y w h) ε ⊆ openRect x y w h := fun _ p => p.1
  have hfinite : volume (openRect x y w h) ≠ ⊤ := by
    rw [hU]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfinite' : volume (innerTube (openRect x y w h) ε) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (measure_mono hsub)
  have hsum := tsub_add_cancel_of_le (measure_mono (μ:=volume) hsub)
  rw [← measure_diff hsub hmeas.nullMeasurableSet hfinite'] at hsum
  rw [exact_rectangle_core_area x y w h ε he,hU] at hsum
  apply_fun ENNReal.toReal at hsum
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      hfinite'] at hsum
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at hsum
  rw [max_eq_left hw,max_eq_left hh] at hsum
  linarith

theorem printed_room_pair_tube_area (D : ℝ) (q n : ℕ) (A : Bool) (i j : ℕ) {ε : ℝ}
    (he : 0<ε) :
    let r := radius D q n
    let tube := fun k => (volume (innerTube (openRect (colX D q n A k)
      (rowY D q n i) (roomWidth D q n A k) r) ε)).toReal
    tube (2*j) + tube (2*j+1) = r^2 * pairTube (ε/r) := by
  dsimp only
  let r := radius D q n
  have hr : 0<r := radius_pos _ _ _
  have hm : ∀ w : ℝ, max (r*w-2*ε) 0 = r*max (w-2*(ε/r)) 0 := by
    intro w
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero]
    congr 1
    field_simp [ne_of_gt hr]
  have hw (k : ℕ) : 0 ≤ roomWidth D q n A k :=
    mul_nonneg hr.le (le_trans zero_le_one (generatorWidth_ge _ _))
  rw [real_rect_tube_area _ _ _ _ _ (hw _) hr.le he,
      real_rect_tube_area _ _ _ _ _ (hw _) hr.le he]
  change r*generatorWidth A (2*j)*r - max (r*generatorWidth A (2*j)-2*ε) 0 *
      max (r-2*ε) 0 + (r*generatorWidth A (2*j+1)*r -
      max (r*generatorWidth A (2*j+1)-2*ε) 0 * max (r-2*ε) 0) = _
  have hm1 : max (r-2*ε) 0 = r*max (1-2*(ε/r)) 0 := by simpa using hm 1
  rw [hm, hm, hm1]
  have hx : (r*generatorWidth A (2*j)*r - r*max (generatorWidth A (2*j)-2*(ε/r)) 0 *
        (r*max (1-2*(ε/r)) 0) +
      (r*generatorWidth A (2*j+1)*r - r*max (generatorWidth A (2*j+1)-2*(ε/r)) 0 *
        (r*max (1-2*(ε/r)) 0))) =
      r^2*(generatorWidth A (2*j)+generatorWidth A (2*j+1) -
        (coreArea (generatorWidth A (2*j)) (ε/r) +
          coreArea (generatorWidth A (2*j+1)) (ε/r))) := by unfold coreArea; ring
  rw [hx,generatorWidth_pair]
  have e : Even (2*j) := ⟨j,by omega⟩
  have o : ¬Even (2*j+1) := by rintro ⟨k,h⟩; omega
  change _ = r^2 * pairTube (ε/r)
  cases A <;> simp only [generatorWidth, Bool.false_eq_true, Bool.true_eq, if_false, if_true, e, o, pairTube]
  · ring
  · rw [corePair_matched (div_nonneg he.le hr.le)]

#print axioms printed_room_pair_tube_area
end EndoJordan
