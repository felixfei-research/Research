import EndoPaperTileCount
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def endoRoomMixedTerm (D : ℝ) (q : ℕ) (E : ℝ) (k : RoomId q) : ℝ :=
  endoMixedCount (roomWidth (endoRoomType (printedBlockSignal q k.1) k.2.2.val)) 1 (E*radius D q k.1^2)
    (endoNormalizedWindow D q (endoRoomType (printedBlockSignal q k.1) k.2.2.val) k.1)

theorem endo_room_mixed_count_sum {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    Summable (endoRoomMixedTerm D q E) ∧
    (∑' k : RoomId q,endoRoomMixedTerm D q E k)=mixedRoomCounts D (2*q) (endoPaperMixedCount D q) E := by
  let M := endoPaperMixedCount D q
  obtain ⟨W,bounds,ground,stable⟩:=endo_paper_room_excess D q
  let F : ℕ→ℝ := fun j=>pairMixed M j (paperSignal (2*q) j) (E*paperScale D (2*q) j^2)
  have hA := sum_paperPairCount (energy:=E) hd hD (2*q) (paperSignal (2*q))
  have hB := excess_summable hd hD (2*q) W M E 1 hE zero_lt_one ground
  have hF : Summable F := by
    apply (hA.add hB).congr
    intro j
    dsimp [F,pairExcess]
    ring
  have hP : Summable (F ∘ pairIndex q) := (pairIndex q).summable_iff.mpr hF
  let C (n : ℕ) (s : Fin 3) : ℝ :=
    endoMixedCount (roomWidth s) 1 (E*radius D q n^2) (endoNormalizedWindow D q s n)
  let G (n : ℕ) : ℝ := if printedBlockSignal q n then C n 0+C n 1 else 2*C n 2
  have hFG (k : PairId q) : F (pairIndex q k)=G k.1 := by
    dsimp [F,G]
    rw [paperScale_pairIndex,endo_pair_signal_exact]
    unfold pairMixed
    have HH (s : Fin 3) : M (pairIndex q k) s (E*radius D q k.1^2)=C k.1 s := by
      dsimp [M,endoPaperMixedCount,endoPhysicalRoomCount,C]
      rw [endo_pair_window_exact]
    simp_rw [HH]
  have hG : Summable (fun k : PairId q=>G k.1) := hP.congr (fun k=>hFG k)
  have hblock : Summable (fun n=>(blockPairCount q n:ℝ)*G n) := by
    have H := ((summable_sigma_of_nonneg (f:=fun k : PairId q=>G k.1) (fun k=>by dsimp [G,C];split_ifs <;> positivity)).mp hG).2
    simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using H
  have hsum (n : ℕ) :
    (∑' i : Fin (rows q n) × Fin (2*rows q n),endoRoomMixedTerm D q E ⟨n,i⟩)=
      (blockPairCount q n:ℝ)*G n := by
    rw [tsum_fintype]
    exact endo_room_pair_sum D q n (printedBlockSignal q n) E (C n)
  have hR : Summable (endoRoomMixedTerm D q E) := by
    apply (summable_sigma_of_nonneg (fun _=>Nat.cast_nonneg _)).mpr
    refine ⟨fun n=>(hasSum_fintype _).summable,?_⟩
    exact hblock.congr (fun n=>(hsum n).symm)
  refine ⟨hR,?_⟩
  rw [hR.tsum_sigma' (fun n=>(hasSum_fintype _).summable)]
  simp_rw [hsum]
  have HS := hG.tsum_sigma' (fun n=>(hasSum_fintype _).summable)
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at HS
  rw [←HS]
  calc
    _ = ∑' k : PairId q,F (pairIndex q k) := tsum_congr fun k=>(hFG k).symm
    _ = _ := (pairIndex q).tsum_eq F

#print axioms endo_room_mixed_count_sum
end EndoConnected
