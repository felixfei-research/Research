import EndoBlockEmptyArea
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal BigOperators Function

def slabBox (D : ℝ) (q n : ℕ) : Set Plane := rect (originX D q n) 0 (boxX D q n+interGap D q n) (boxY D q n)
theorem bareRooms_subset_slab (D : ℝ) (q n : ℕ) (A : Bool) :
    bareRooms D q n A ⊆ slabBox D q n := by
  intro z hz
  obtain ⟨⟨i,j⟩,h⟩ := mem_iUnion.mp hz
  change (colX D q n A j.val < z.1 ∧ z.1 < colX D q n A j.val+roomWidth D q n A j.val) ∧
    (rowY D q n i.val < z.2 ∧ z.2 < rowY D q n i.val+radius D q n) at h
  have H₁ := roomRight_le_edge D q n A j.val j.isLt
  have H₂ := rowTop_le_edge D q n i.val i.isLt
  have H₀ : 0≤rowY D q n i.val := by unfold rowY; exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (radius_pos _ _ _).le (gap_pos _ _ _).le)
  have hg : 0 ≤ interGap D q n := (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
  exact ⟨⟨(origin_le_colX D q n A j.val).trans h.1.1.le,h.1.2.le.trans (by linarith)⟩,
    ⟨H₀.trans h.2.1.le,by simpa using h.2.2.le.trans H₂⟩⟩

theorem slabBox_volume (D : ℝ) (q n : ℕ) :
    volume (slabBox D q n) = ENNReal.ofReal ((boxX D q n+interGap D q n)*boxY D q n) := by
  simp only [slabBox,rect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,zero_add,sub_zero,
    add_sub_cancel_left]
  have hI : 0 ≤ interGap D q n := (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
  exact (ENNReal.ofReal_mul (add_nonneg (boxX_pos D q n).le hI)).symm

theorem slabBox_empty_area {D : ℝ} (hD : 0<D) (q n : ℕ) (A : Bool) :
    volume (slabBox D q n \ bareRooms D q n A) ≤
      ENNReal.ofReal (9*(rows q n:ℝ)^2*radius D q n*gap D q n) := by
  let B := slabBox D q n
  let R := bareRooms D q n A
  have hB : volume B ≠ ⊤ := by rw [slabBox_volume]; exact ENNReal.ofReal_ne_top
  have hR : volume R ≠ ⊤ := by rw [bareRooms_measure]; exact ENNReal.ofReal_ne_top
  have hDiff : volume (B\R) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono diff_subset)
  have hM : MeasurableSet R := MeasurableSet.iUnion (fun _ => (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
  have H := tsub_add_cancel_of_le (measure_mono (μ:=volume) (bareRooms_subset_slab D q n A))
  rw [← measure_diff (bareRooms_subset_slab D q n A) hM.nullMeasurableSet hR] at H
  apply_fun ENNReal.toReal at H
  rw [ENNReal.toReal_add hDiff hR,bareRooms_measure,slabBox_volume] at H
  have hI : 0 ≤ interGap D q n := (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal
      (mul_nonneg (add_nonneg (boxX_pos D q n).le hI) (boxY_pos D q n).le)] at H
  apply (ENNReal.toReal_le_toReal hDiff ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by
    exact mul_nonneg (mul_nonneg (by positivity) (radius_pos _ _ _).le) (gap_pos _ _ _).le)]
  let m := (rows q n:ℝ)
  let r := radius D q n
  let g := gap D q n
  have hm : 0≤m := Nat.cast_nonneg _
  have hr : 0<r := radius_pos _ _ _
  have hg : 0<g := gap_pos _ _ _
  have hgr : g≤r := (gap_lt_radius D q n).le
  have hg' : interGap D q n ≤ g := mul_le_mul_of_nonneg_right
    (radius_antitone hD q (Nat.le_succ n)) (Real.exp_pos _).le
  have HX : boxX D q n+interGap D q n ≤ m*(5/2*r+2*g) := by
    change m*(5/2)*r+(2*m-1)*g+interGap D q n ≤ _
    nlinarith [hg']
  have HY : boxY D q n ≤ m*(r+g) := by
    change m*r+(m-1)*g ≤ _
    nlinarith
  have HP := mul_le_mul HX HY (boxY_pos D q n).le (by positivity : 0≤m*(5/2*r+2*g))
  have HH : (boxX D q n+interGap D q n)*boxY D q n ≤ (5/2:ℝ)*m^2*r^2 + 9*m^2*r*g := by
    have H0 := mul_le_mul_of_nonneg_right hgr (mul_nonneg (sq_nonneg m) hg.le)
    linarith [show m*(5/2*r+2*g)*(m*(r+g)) =
      (5/2:ℝ)*m^2*r^2+(9/2:ℝ)*m^2*r*g+2*m^2*g^2 by ring,
      show 0≤m^2*r*g from mul_nonneg (mul_nonneg (sq_nonneg _) hr.le) hg.le,
      show m^2*g^2 ≤ m^2*r*g by nlinarith]
  change (volume (slabBox D q n \ bareRooms D q n A)).toReal ≤ 9*m^2*r*g
  change (volume (slabBox D q n \ bareRooms D q n A)).toReal + (5/2:ℝ)*m^2*r^2 =
    (boxX D q n+interGap D q n)*boxY D q n at H
  linarith

#print axioms slabBox_empty_area
end EndoJordan
