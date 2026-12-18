import EndoJoinedInnerLimit
import EndoBoxCollar
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal BigOperators Function

def bareBox (D : ℝ) (q n : ℕ) : Set Plane := rect (originX D q n) 0 (boxX D q n) (boxY D q n)
def bareRooms (D : ℝ) (q n : ℕ) (A : Bool) : Set Plane :=
   ⋃ k : Fin (rows q n) × Fin (2*rows q n), openRect (colX D q n A k.2.val)
     (rowY D q n k.1.val) (roomWidth D q n A k.2.val) (radius D q n)

theorem bareRooms_measure (D : ℝ) (q n : ℕ) (A : Bool) :
    volume (bareRooms D q n A) = ENNReal.ofReal ((5/2:ℝ)*(rows q n:ℝ)^2*radius D q n^2) := by
  unfold bareRooms
  rw [measure_iUnion]
  · have h (i : Fin (rows q n) × Fin (2*rows q n)) :
      volume (openRect (colX D q n A i.2.val) (rowY D q n i.1.val) (roomWidth D q n A i.2.val)
          (radius D q n)) = ENNReal.ofReal (roomWidth D q n A i.2.val*radius D q n) := by
      simp only [openRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
      rw [show colX D q n A i.2.val + roomWidth D q n A i.2.val-colX D q n A i.2.val=
          roomWidth D q n A i.2.val by ring,
        show rowY D q n i.1.val+radius D q n-rowY D q n i.1.val=radius D q n by ring,
        ENNReal.ofReal_mul (roomWidth_pos _ _ _ _ _).le]
    simp_rw [h]
    rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range]
      -- Reduce both generator choices to common total width.
      convert congrArg (fun v : ℝ => (rows q n:ℝ)*(v*radius D q n))
        (row_width_sum D q n A (rows q n)) using 1 <;> ring
    · intro i _
      exact mul_nonneg (roomWidth_pos _ _ _ _ _).le (radius_pos _ _ _).le
  · intro i j hij
    have HP : (⟨n,i⟩ : RoomId q)≠⟨n,j⟩ := by
      intro e
      apply hij
      exact Sigma.mk.inj_iff.mp e |>.2 |> eq_of_heq
    let C : ℕ → Bool := fun _ => A
    -- Geometric disjointness of rooms within the block does not need a restriction on D.
    have H : Disjoint (room D q n A i.1.val i.2.val) (room D q n A j.1.val j.2.val) := by
      rcases i with ⟨i,k⟩
      rcases j with ⟨j,l⟩
      by_cases e : i=j
      · subst j
        have h : k≠l := fun e => hij (by rw [e])
        rcases lt_or_gt_of_ne h with H|H
        · exact rooms_disjoint_columns (D:=D) (A:=C) n i H
        · exact (rooms_disjoint_columns (D:=D) (A:=C) n i H).symm
      · rcases lt_or_gt_of_ne e with H|H
        · exact rooms_disjoint_rows (D:=D) (A:=C) n H k l
        · exact (rooms_disjoint_rows (D:=D) (A:=C) n H l k).symm
    exact H.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  · exact fun _ => (isOpen_Ioo.prod isOpen_Ioo).measurableSet

theorem bareRooms_subset_box (D : ℝ) (q n : ℕ) (A : Bool) :
    bareRooms D q n A ⊆ bareBox D q n := by
  intro z hz
  obtain ⟨⟨i,j⟩,h⟩ := mem_iUnion.mp hz
  change (colX D q n A j.val < z.1 ∧ z.1 < colX D q n A j.val+roomWidth D q n A j.val) ∧
    (rowY D q n i.val < z.2 ∧ z.2 < rowY D q n i.val+radius D q n) at h
  have H₁ := roomRight_le_edge D q n A j.val j.isLt
  have H₂ := rowTop_le_edge D q n i.val i.isLt
  have H₀ : 0≤rowY D q n i.val := by unfold rowY; exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (radius_pos _ _ _).le (gap_pos _ _ _).le)
  exact ⟨⟨(origin_le_colX D q n A j.val).trans h.1.1.le,h.1.2.le.trans H₁⟩,
    ⟨H₀.trans h.2.1.le,by simpa using h.2.2.le.trans H₂⟩⟩

theorem bareBox_volume (D : ℝ) (q n : ℕ) :
    volume (bareBox D q n) = ENNReal.ofReal (boxX D q n*boxY D q n) := by
  simp only [bareBox,rect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,zero_add,sub_zero,
    add_sub_cancel_left,ENNReal.ofReal_mul (boxX_pos D q n).le]

theorem bareBox_empty_area (D : ℝ) (q n : ℕ) (A : Bool) :
    volume (bareBox D q n \ bareRooms D q n A) ≤
      ENNReal.ofReal (7*(rows q n:ℝ)^2*radius D q n*gap D q n) := by
  let B := bareBox D q n
  let R := bareRooms D q n A
  have hB : volume B ≠ ⊤ := by rw [bareBox_volume]; exact ENNReal.ofReal_ne_top
  have hR : volume R ≠ ⊤ := by rw [bareRooms_measure]; exact ENNReal.ofReal_ne_top
  have hD : volume (B\R) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono diff_subset)
  have hM : MeasurableSet R := MeasurableSet.iUnion (fun _ => (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
  have H := tsub_add_cancel_of_le (measure_mono (μ:=volume) (bareRooms_subset_box D q n A))
  rw [← measure_diff (bareRooms_subset_box D q n A) hM.nullMeasurableSet hR] at H
  apply_fun ENNReal.toReal at H
  rw [ENNReal.toReal_add hD hR,bareRooms_measure,bareBox_volume] at H
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal
      (mul_nonneg (boxX_pos D q n).le (boxY_pos D q n).le)] at H
  apply (ENNReal.toReal_le_toReal hD ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by
    exact mul_nonneg (mul_nonneg (by positivity) (radius_pos _ _ _).le) (gap_pos _ _ _).le)]
  let m := (rows q n:ℝ)
  let r := radius D q n
  let g := gap D q n
  have hm : 0≤m := Nat.cast_nonneg _
  have hr : 0<r := radius_pos _ _ _
  have hg : 0<g := gap_pos _ _ _
  have hgr : g≤r := (gap_lt_radius D q n).le
  have HX : boxX D q n ≤ m*(5/2*r+2*g) := by
    change m*(5/2)*r+(2*m-1)*g ≤ _
    nlinarith
  have HY : boxY D q n ≤ m*(r+g) := by
    change m*r+(m-1)*g ≤ _
    nlinarith
  have HP := mul_le_mul HX HY (boxY_pos D q n).le (by positivity : 0≤m*(5/2*r+2*g))
  have HH : boxX D q n*boxY D q n ≤ (5/2:ℝ)*m^2*r^2 + 7*m^2*r*g := by
    have H0 := mul_le_mul_of_nonneg_right hgr (mul_nonneg (sq_nonneg m) hg.le)
    linarith [show m*(5/2*r+2*g)*(m*(r+g)) =
      (5/2:ℝ)*m^2*r^2+(9/2:ℝ)*m^2*r*g+2*m^2*g^2 by ring,
      show 0≤m^2*r*g from mul_nonneg (mul_nonneg (sq_nonneg _) hr.le) hg.le,
      show m^2*g^2 ≤ m^2*r*g by nlinarith]
  change (volume (bareBox D q n \ bareRooms D q n A)).toReal ≤ 7*m^2*r*g
  change (volume (bareBox D q n \ bareRooms D q n A)).toReal + (5/2:ℝ)*m^2*r^2 =
    boxX D q n*boxY D q n at H
  linarith

#print axioms bareBox_empty_area
end EndoJordan
