import EndoSlabEmptyArea
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal BigOperators

abbrev LocalTileId (q n : ℕ) :=
    (Fin (rows q n) × Fin (2*rows q n)) ⊕ PassageAtBlock q n
def localTileX (D : ℝ) (q n : ℕ) (A : Bool) (k : LocalTileId q n) : ℝ :=
    k.elim (fun r => colX D q n A r.2.val) (fun p => passX D q (fun _=>A) ⟨n,p⟩)
def localTileY (D : ℝ) (q n : ℕ) (A : Bool) (k : LocalTileId q n) : ℝ :=
    k.elim (fun r => rowY D q n r.1.val) (fun p => passY D q (fun _=>A) ⟨n,p⟩)
def localTileW (D : ℝ) (q n : ℕ) (A : Bool) (k : LocalTileId q n) : ℝ :=
    k.elim (fun r => roomWidth D q n A r.2.val) (fun p => passSide D q ⟨n,p⟩)
def localTileH (D : ℝ) (q n : ℕ) (A : Bool) (k : LocalTileId q n) : ℝ :=
    k.elim (fun _ => radius D q n) (fun p => passSide D q ⟨n,p⟩)

theorem local_tile_eq (D : ℝ) (q n : ℕ) (A : Bool) :
    assembledBlock D q n A = ⋃ k, rect (localTileX D q n A k)
      (localTileY D q n A k) (localTileW D q n A k) (localTileH D q n A k) := by
  ext z
  constructor
  · rintro (((hR|hH)|hV)|hI)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hR
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨.inl (i,j),hj⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hH
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨.inr (.inl (i,j)),hj⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hV
      exact mem_iUnion.mpr ⟨.inr (.inr (.inl i)),hi⟩
    · exact mem_iUnion.mpr ⟨.inr (.inr (.inr ())),hI⟩
  · intro h
    obtain ⟨(⟨i,j⟩|⟨i,j⟩|i|u),h⟩ := mem_iUnion.mp h
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h⟩⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h⟩⟩)))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    · exact Or.inr h

theorem local_tile_count (q n : ℕ) : Fintype.card (LocalTileId q n) ≤ 6*(rows q n)^2 := by
  unfold LocalTileId
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have h := passage_count_le q n
  have H : rows q n*(2*rows q n) = 2*(rows q n)^2 := by ring
  rw [H]
  omega

theorem local_tile_sizes {D : ℝ} (hD : 0<D) (q n : ℕ) (A : Bool) (k : LocalTileId q n) :
    0≤localTileW D q n A k ∧ 0≤localTileH D q n A k ∧
      localTileW D q n A k+localTileH D q n A k≤(5/2)*radius D q n := by
  rcases k with (⟨i,j⟩|p)
  · refine ⟨(roomWidth_pos _ _ _ _ _).le,(radius_pos _ _ _).le,?_⟩
    change roomWidth D q n A j.val+radius D q n ≤ _
    unfold roomWidth
    have H : generatorWidth A j.val ≤ (3/2:ℝ) := by unfold generatorWidth; split_ifs <;> norm_num
    nlinarith [mul_le_mul_of_nonneg_left H (radius_pos D q n).le]
  · refine ⟨passSide_nonneg _ _ _,passSide_nonneg _ _ _,?_⟩
    change passSide D q ⟨n,p⟩+passSide D q ⟨n,p⟩≤_
    have H : passSide D q ⟨n,p⟩≤radius D q n := by
      rcases p with (h|h|h)
      · exact (gap_lt_radius _ _ _).le
      · exact (gap_lt_radius _ _ _).le
      · exact (interGap_lt_next D q n).le.trans (radius_antitone hD q (Nat.le_succ _))
    linarith [radius_pos D q n]

def localExterior (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (ε : ℝ) : Set Plane :=
  {x | x∈slabBox D q n ∧ x∉assembledClosed D q A ∧
    ∃ y∈assembledBlock D q n (A n), euclidDistance x y < ε}

theorem localExterior_bound {D : ℝ} (hD : 0<D) (q n : ℕ) (A : ℕ→Bool) {ε : ℝ}
    (he : 0<ε) :
    volume (localExterior D q n A ε) ≤ ENNReal.ofReal
      (84*(rows q n:ℝ)^2*radius D q n*min (gap D q n) ε) := by
  rcases le_total (gap D q n) ε with H|H
  · rw [min_eq_left H]
    have hsub : localExterior D q n A ε⊆ slabBox D q n \ bareRooms D q n (A n) := by
      rintro z ⟨hz,hn,_⟩
      refine ⟨hz,?_⟩
      intro hh
      obtain ⟨⟨i,j⟩,hi⟩ := mem_iUnion.mp hh
      apply hn
      exact interior_subset (openRoomAt_subdomain (D:=D) (A:=A) ⟨n,i,j⟩
        (by rw [openRoomAt_eq_openRect]; exact hi))
    refine ((measure_mono hsub).trans (slabBox_empty_area hD q n (A n))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (rows q n:ℝ)) (radius_pos D q n).le)
      (gap_pos D q n).le]
  · rw [min_eq_right H]
    let C := fun k : LocalTileId q n =>
      symmetricBoxCollar (localTileX D q n (A n) k) (localTileY D q n (A n) k)
      (localTileW D q n (A n) k) (localTileH D q n (A n) k) ε
    have hsub : localExterior D q n A ε⊆⋃ k, C k := by
      rintro z ⟨hz,hn,y,hy,hε⟩
      rw [local_tile_eq] at hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨k,metric_near_rect_outside_bbox ?_ hk hε⟩
      intro h
      apply hn
      apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨n,?_⟩
      rw [local_tile_eq]
      exact mem_iUnion.mpr ⟨k,prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self h⟩
    refine ((measure_mono hsub).trans (measure_iUnion_le _)).trans ?_
    have hv (k : LocalTileId q n) : volume (C k) ≤ ENNReal.ofReal (14*ε*radius D q n) := by
      obtain ⟨hw,hh,Hs⟩ := local_tile_sizes hD q n (A n) k
      refine (boxCollar_bound _ _ _ _ hw hh he.le).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have Hε := H.trans (gap_lt_radius D q n).le
      nlinarith [mul_le_mul_of_nonneg_left Hs he.le,mul_le_mul_of_nonneg_left Hε he.le]
    refine (ENNReal.tsum_le_tsum hv).trans ?_
    rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hN : (Fintype.card (LocalTileId q n):ℝ)≤6*(rows q n:ℝ)^2 := by
      exact_mod_cast local_tile_count q n
    calc
      _ ≤ (6*(rows q n:ℝ)^2)*(14*ε*radius D q n) :=
        mul_le_mul_of_nonneg_right hN (mul_nonneg (by positivity) (radius_pos _ _ _).le)
      _ = _ := by ring

#print axioms localExterior_bound
end EndoJordan
