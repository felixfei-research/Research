import EndoPassageTiles
import EndoWindowLocalization
noncomputable section
namespace EndoJordan
open Set Filter MeasureTheory
open scoped Topology ENNReal Function BigOperators

def totalWindowBudget (D : ℝ) (q : ℕ) : ℝ :=
    ∑' n, (rows q n : ℝ)^2 * tileGapBudget D q n

theorem totalWindowBudget_nonneg (D : ℝ) (q : ℕ) : 0≤totalWindowBudget D q :=
  tsum_nonneg (fun n => mul_nonneg (sq_nonneg _) (tileGapBudget_nonneg D q n))

theorem volume_doorYRange_le (D : ℝ) (q n i : ℕ) :
    volume (doorYRange D q n i) ≤ ENNReal.ofReal (tileGapBudget D q n) := by
  have a (j : ℕ) : 0 ≤ interGap D q j := (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
  unfold doorYRange
  apply ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)).trans
  simp only [Real.volume_Icc]
  rw [show horY D q n i+gap D q n-horY D q n i=gap D q n by ring,
      show interY D q n+interGap D q n-interY D q n=interGap D q n by ring,
      show interY D q (n-1)+interGap D q (n-1)-interY D q (n-1)=interGap D q (n-1) by ring,
      ← ENNReal.ofReal_add (gap_pos D q n).le (a n),
      ← ENNReal.ofReal_add (add_nonneg (gap_pos D q n).le (a n)) (a (n-1))]
  exact le_rfl

theorem volume_doorXRange_le (D : ℝ) (q n : ℕ) (A : Bool) :
    volume (doorXRange D q n A) ≤ ENNReal.ofReal (tileGapBudget D q n) := by
  unfold doorXRange
  rw [Real.volume_Icc,show vertX D q n A+gap D q n-vertX D q n A=gap D q n by ring]
  apply ENNReal.ofReal_le_ofReal
  have a (j : ℕ) : 0 ≤ interGap D q j := (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
  unfold tileGapBudget
  linarith [a n,a (n-1)]

theorem actual_loss_budget {D : ℝ} (hD : 1<D) (hD₂ : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) {ε : ℝ} (he : 0≤ε) :
    volume (placedRoomTube D q A ε \ innerTube (assembledDomain D q A) ε) ≤
      ENNReal.ofReal (ε*(8*totalWindowBudget D q)) := by
  unfold placedRoomTube
  rw [iUnion_diff]
  apply (measure_iUnion_le _).trans
  have H (k : RoomId q) :
      volume (innerTube (openRoomAt D q A k) ε \ innerTube (assembledDomain D q A) ε) ≤
        ENNReal.ofReal (4*ε*tileGapBudget D q k.1) := by
    refine (actual_room_loss_measurable_bound hD hD₂ q hq A k ε).trans ?_
    calc
      _ ≤ ENNReal.ofReal ε * (2*ENNReal.ofReal (tileGapBudget D q k.1) +
          2*ENNReal.ofReal (tileGapBudget D q k.1)) :=
        mul_le_mul_left' (add_le_add (mul_le_mul_left' (volume_doorYRange_le _ _ _ _) 2)
          (mul_le_mul_left' (volume_doorXRange_le _ _ _ _) 2)) _
      _ = _ := by
        rw [← add_mul,show (2:ℝ≥0∞)+2=ENNReal.ofReal (4:ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4), ← ENNReal.ofReal_mul he]
        congr 1
        ring
  refine (ENNReal.tsum_le_tsum H).trans ?_
  rw [ENNReal.tsum_sigma' (fun k : RoomId q => ENNReal.ofReal (4*ε*tileGapBudget D q k.1))]
  have G : ∀ n : ℕ,
      (∑' _ : Fin (rows q n) × Fin (2*rows q n), ENNReal.ofReal (4*ε*tileGapBudget D q n)) =
        ENNReal.ofReal (8*ε*((rows q n:ℝ)^2*tileGapBudget D q n)) := by
    intro n
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    congr 1
    ring
  simp_rw [G]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (tileGapBudget_nonneg D q n)))
      ((tileGapBudget_summable (by linarith : 0<D) q).mul_left (8*ε))]
  rw [tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal (by unfold totalWindowBudget; ring_nf; exact le_rfl)

def passageTube (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) : Set Plane :=
  ⋃ k, innerTube (openPassAt D q A k) ε

theorem actual_passage_tube_budget {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool)
    {ε : ℝ} (he : 0<ε) :
    volume (passageTube D q A ε) ≤ ENNReal.ofReal (ε*(16*totalWindowBudget D q)) := by
  unfold passageTube
  apply (measure_iUnion_le _).trans
  have H (k : PassageId q) :
      volume (innerTube (openPassAt D q A k) ε) ≤ ENNReal.ofReal (4*ε*tileGapBudget D q k.1) := by
    unfold openPassAt
    apply (innerTube_rectangle_bound _ _ _ _ (passSide_nonneg _ _ _) (passSide_nonneg _ _ _) he).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_left (passSide_le_budget D q k) he.le]
  refine (ENNReal.tsum_le_tsum H).trans ?_
  rw [ENNReal.tsum_sigma' (fun k : PassageId q => ENNReal.ofReal (4*ε*tileGapBudget D q k.1))]
  refine (ENNReal.tsum_le_tsum (g:=fun n => ENNReal.ofReal (16*ε*((rows q n:ℝ)^2*tileGapBudget D q n))) ?_).trans ?_
  · intro n
    change (∑' _ : PassageAtBlock q n, ENNReal.ofReal (4*ε*tileGapBudget D q n)) ≤ _
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := passage_count_le q n
    have H' : (Fintype.card (PassageAtBlock q n):ℝ)≤4*(rows q n:ℝ)^2 := by exact_mod_cast h
    calc
      _ ≤ (4*(rows q n:ℝ)^2)*(4*ε*tileGapBudget D q n) := mul_le_mul_of_nonneg_right H'
        (mul_nonneg (by positivity) (tileGapBudget_nonneg D q n))
      _ = _ := by ring
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (tileGapBudget_nonneg D q n)))
      ((tileGapBudget_summable hD q).mul_left (16*ε)),tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (by unfold totalWindowBudget; ring_nf; exact le_rfl)

theorem actual_joined_tube_upper (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) :
    volume (innerTube (assembledDomain D q A) ε) ≤
      volume (placedRoomTube D q A ε) + volume (passageTube D q A ε) := by
  let X := Sum.elim (fun k : RoomId q => colX D q k.1 (A k.1) k.2.2.val) (passX D q A)
  let Y := Sum.elim (fun k : RoomId q => rowY D q k.1 k.2.1.val) (passY D q A)
  let W := Sum.elim (fun k : RoomId q => roomWidth D q k.1 (A k.1) k.2.2.val) (passSide D q)
  let H := Sum.elim (fun k : RoomId q => radius D q k.1) (passSide D q)
  have B : assembledDomain D q A ⊆ {terminalPoint D q}∪⋃ i, rect (X i) (Y i) (W i) (H i) := by
    apply interior_subset.trans
    rw [actual_all_closed_tiles]
    apply union_subset_union_right
    intro z hz
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩
  have T : ∀ i, openRect (X i) (Y i) (W i) (H i)⊆assembledDomain D q A := by
    rintro (i|i)
    · simpa only [openRoomAt_eq_openRect] using (openRoomAt_subdomain (D:=D) (A:=A) i)
    · change openPassAt D q A i⊆_
      unfold openPassAt
      rw [← closed_rect_inner_eq]
      exact interior_mono (closedPassAt_sub_closed D q A i)
  refine (tube_cover_by_open_tiles _ _ _ _ _ B T ε).trans ?_
  have U : (⋃ i, innerTube (openRect (X i) (Y i) (W i) (H i)) ε) =
      placedRoomTube D q A ε ∪ passageTube D q A ε := by
    ext z
    simp only [placedRoomTube,passageTube,mem_iUnion,mem_union]
    constructor
    · rintro ⟨i|i,hi⟩
      · exact Or.inl ⟨i,by rw [openRoomAt_eq_openRect]; exact hi⟩
      · exact Or.inr ⟨i,hi⟩
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · rw [openRoomAt_eq_openRect] at hi
        exact ⟨Sum.inl i,hi⟩
      · exact ⟨Sum.inr i,hi⟩
  rw [U]
  exact measure_union_le _ _

#print axioms actual_loss_budget
#print axioms actual_joined_tube_upper
end EndoJordan
