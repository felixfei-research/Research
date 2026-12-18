import EndoPairPlacement
noncomputable section
namespace EndoJordan
open Set MeasureTheory Filter
open scoped Topology ENNReal Function

theorem openRoomAt_eq_openRect (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : RoomId q) :
    openRoomAt D q A k = openRect (colX D q k.1 (A k.1) k.2.2.val)
      (rowY D q k.1 k.2.1.val) (roomWidth D q k.1 (A k.1) k.2.2.val) (radius D q k.1) := by
  simp only [openRoomAt,closedRoomAt,room,rect,openRect,interior_prod_eq,interior_Icc]

theorem rect_tube_measurable (x y w h ε : ℝ) :
    MeasurableSet (innerTube (openRect x y w h) ε) := by
  rw [open_rect_inner_tube_eq]
  exact (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
    (measurableSet_lt (show Measurable (innerDepth x y w h) by unfold innerDepth; fun_prop)
      measurable_const)

theorem rect_tube_finite (x y w h ε : ℝ) :
    volume (innerTube (openRect x y w h) ε) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono (show innerTube (openRect x y w h) ε⊆openRect x y w h
    from fun _ h => h.1))
  simp only [openRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def groupedRoomTube (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) (p : PairId q) : Set Plane :=
  ⋃ a, innerTube (openRoomAt D q A (pairPlacement q (p,a))) ε

def placedRoomTube (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) : Set Plane :=
  ⋃ k, innerTube (openRoomAt D q A k) ε

theorem placedRoomTube_eq_grouped (D : ℝ) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) :
    placedRoomTube D q A ε = ⋃ p, groupedRoomTube D q A ε p := by
  ext x
  simp only [placedRoomTube,groupedRoomTube,mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨⟨p,a⟩,rfl⟩ := (pairPlacement q).surjective k
    exact ⟨p,a,hk⟩
  · rintro ⟨p,a,h⟩
    exact ⟨_,h⟩

theorem roomTubes_disjoint {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool) (ε : ℝ) :
    Pairwise (Disjoint on fun k : RoomId q => innerTube (openRoomAt D q A k) ε) := by
  intro i j hij
  exact ((printed_closed_rooms_pairwise_disjoint (A:=A) hD) hij).mono
    (fun z hz => interior_subset hz.1) (fun z hz => interior_subset hz.1)

theorem groupedRoomTube_measure {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool)
    {ε : ℝ} (he : 0<ε) (p : PairId q) :
    volume (groupedRoomTube D q A ε p) ≠ ⊤ ∧
      (volume (groupedRoomTube D q A ε p)).toReal =
        (radius D q p.1)^2*pairTube (ε/radius D q p.1) := by
  let T := fun k => innerTube (openRoomAt D q A (pairPlacement q (p,k))) ε
  have hm : ∀ a, MeasurableSet (T a) := fun a => by
    unfold T
    rw [openRoomAt_eq_openRect]
    exact rect_tube_measurable _ _ _ _ _
  have hd : Pairwise (Disjoint on T) := fun a b hab =>
    roomTubes_disjoint hD q A ε (fun e => hab (congrArg Prod.snd ((pairPlacement q).injective e)))
  have hv : ∀ a, volume (T a) ≠ ⊤ := fun a => by
    unfold T
    rw [openRoomAt_eq_openRect]
    exact rect_tube_finite _ _ _ _ _
  change volume (⋃ a, T a) ≠ ⊤ ∧ (volume (⋃ a, T a)).toReal = _
  rw [measure_iUnion hd hm,tsum_fintype,Fin.sum_univ_two]
  refine ⟨ENNReal.add_ne_top.mpr ⟨hv 0,hv 1⟩,?_⟩
  rw [ENNReal.toReal_add (hv 0) (hv 1)]
  have hcoords := pairPlacement_coords q p
  let u := ((finCongr (pow_two (rows q p.1))).trans finProdFinEquiv.symm) p.2
  have ht (a : Fin 2) : T a = innerTube (openRect
      (colX D q p.1 (A p.1) (2*u.2.val+a.val)) (rowY D q p.1 u.1.val)
      (roomWidth D q p.1 (A p.1) (2*u.2.val+a.val)) (radius D q p.1)) ε := by
    unfold T
    rw [openRoomAt_eq_openRect]
    change innerTube (openRect
      (colX D q p.1 (A p.1) (a.val + 2*u.2.val)) (rowY D q p.1 u.1.val)
      (roomWidth D q p.1 (A p.1) (a.val+2*u.2.val)) (radius D q p.1)) ε = _
    rw [Nat.add_comm a.val]
  rw [ht 0,ht 1]
  simpa using printed_room_pair_tube_area D q p.1 (A p.1) u.1.val u.2.val he

theorem actual_placed_room_sum {D : ℝ} (hD : 0<D) (q : ℕ) (A : ℕ→Bool)
    {ε : ℝ} (he : 0<ε) :
    (volume (placedRoomTube D q A ε)).toReal = flattenedRoomTubeSum D q ε := by
  rw [placedRoomTube_eq_grouped,measure_iUnion]
  · rw [ENNReal.tsum_toReal_eq (fun p => (groupedRoomTube_measure hD q A he p).1)]
    unfold flattenedRoomTubeSum
    rw [← (pairIndex q).tsum_eq]
    apply tsum_congr
    intro p
    rw [(groupedRoomTube_measure hD q A he p).2,paperScale_pairIndex]
  · intro p p' hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    obtain ⟨a',ha'⟩ := mem_iUnion.mp hz'
    exact disjoint_left.mp (roomTubes_disjoint hD q A ε (fun e =>
      hne (congrArg Prod.fst ((pairPlacement q).injective e)))) ha ha'
  · intro p
    apply MeasurableSet.iUnion
    intro a
    rw [openRoomAt_eq_openRect]
    exact rect_tube_measurable _ _ _ _ _

theorem actual_placed_room_tube_limit {D : ℝ} (hD : 1<D) (hD₂ : D<2)
    (q : ℕ) (A : ℕ→Bool) :
    Tendsto (fun ε : ℝ => ε^(D-2) * (volume (placedRoomTube D q A ε)).toReal)
      (𝓝[>] 0) (𝓝 (tubeLimitConstant D)) := by
  apply (printed_flattened_room_tube_limit hD hD₂ q).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0<ε)
  rw [actual_placed_room_sum (by linarith : 0<D) q A he]

#print axioms actual_placed_room_tube_limit
end EndoJordan
