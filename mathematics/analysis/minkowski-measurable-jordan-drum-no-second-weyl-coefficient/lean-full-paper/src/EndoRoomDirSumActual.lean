import EndoGlobalLowerCount
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

def endoRoomDirTerm (D : ℝ) (q : ℕ) (E : ℝ) (k : RoomId q) : ℝ :=
  roomLower (endoRoomType (printedBlockSignal q k.1) k.2.2.val) (E*radius D q k.1^2)

theorem endo_room_dir_count_sum {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    Summable (endoRoomDirTerm D q E) ∧
    (∑' k : RoomId q,endoRoomDirTerm D q E k)=paperCount D (2*q) (paperSignal (2*q)) E := by
  let F : ℕ→ℝ := fun j=>pairCount (paperSignal (2*q) j) (E*paperScale D (2*q) j^2)
  have hF : Summable F := sum_paperPairCount (energy:=E) hd hD (2*q) (paperSignal (2*q))
  have hP : Summable (F ∘ pairIndex q) := (pairIndex q).summable_iff.mpr hF
  let C (n : ℕ) (s : Fin 3) : ℝ :=
    roomLower s (E*radius D q n^2)
  let G (n : ℕ) : ℝ := if printedBlockSignal q n then C n 0+C n 1 else 2*C n 2
  have hFG (k : PairId q) : F (pairIndex q k)=G k.1 := by
    dsimp [F,G]
    rw [paperScale_pairIndex,endo_pair_signal_exact]
    cases printedBlockSignal q k.1 <;> simp [pairCount,C,roomLower,roomWidth,count]
  have hG : Summable (fun k : PairId q=>G k.1) := hP.congr (fun k=>hFG k)
  have hblock : Summable (fun n=>(blockPairCount q n:ℝ)*G n) := by
    have H := ((summable_sigma_of_nonneg (f:=fun k : PairId q=>G k.1) (fun k=>by dsimp [G,C];split_ifs <;> positivity)).mp hG).2
    simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using H
  have hsum (n : ℕ) :
    (∑' i : Fin (rows q n) × Fin (2*rows q n),endoRoomDirTerm D q E ⟨n,i⟩)=
      (blockPairCount q n:ℝ)*G n := by
    rw [tsum_fintype]
    exact endo_room_pair_sum D q n (printedBlockSignal q n) E (C n)
  have hR : Summable (endoRoomDirTerm D q E) := by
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

#print axioms endo_room_dir_count_sum
end EndoConnected
