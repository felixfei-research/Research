import EndoPassageWindowUpper
import EndoConnectedSpectrum
import EndoPrintedConnected
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def endoPaperWindow (D : ℝ) (q : ℕ) (s : Fin 3) (j : ℕ) : Set Plane :=
  endoNormalizedWindow D q s (blockIndex (2*q) j-1)
def endoPaperMixedCount (D : ℝ) (q : ℕ) (j : ℕ) (s : Fin 3) (t : ℝ) : ℕ :=
  endoPhysicalRoomCount (endoPaperWindow D q) j s t

theorem endo_paperWindow_tendsto (D : ℝ) (q : ℕ) (s : Fin 3) :
    Tendsto (fun j=>endoBoundaryVolume (roomWidth s) 1 (endoPaperWindow D q s j)) atTop (𝓝 0) := by
  apply (endo_normalized_window_tendsto D q s).comp
  exact tendsto_atTop.mpr fun n=>(tendsto_atTop.mp (blockIndex_inf (2*q)) (n+1)).mono fun j hj=>by omega

theorem endo_paper_room_excess (D : ℝ) (q : ℕ) :
    ∃ N : ℕ, (∀ j v, 0≤v → 0≤pairExcess (endoPaperMixedCount D q) (2*q) j v ∧ pairExcess (endoPaperMixedCount D q) (2*q) j v≤8*(1+Real.sqrt v)) ∧
    (∀ j≥N, ∀ v, 0≤v → v<1 → pairExcess (endoPaperMixedCount D q) (2*q) j v=0) ∧
    (∀ (k : ℕ→ℕ) (v : ℕ→ℝ) (w : ℝ), Tendsto k atTop atTop → Tendsto v atTop (𝓝 w) →
      0≤w → w∉badEnergies → ∀ᶠ n in atTop, pairExcess (endoPaperMixedCount D q) (2*q) (k n) (v n)=0) :=
  endo_physical_room_excess (endoPaperWindow D q) (endo_paperWindow_tendsto D q) (2*q)

theorem endo_pair_index_block (q : ℕ) (k : PairId q) : blockIndex (2*q) (pairIndex q k)=k.1+1 := by
  rcases k with ⟨n,i⟩
  change blockIndex (2*q) (blockEdge (2*q) n+i.val)=n+1
  apply blockIndex_of_le_lt (Nat.le_add_right ..)
  rw [blockEdge_rows]
  simpa [blockPairCount] using i.isLt

theorem endo_pair_window_exact (D : ℝ) (q : ℕ) (k : PairId q) (s : Fin 3) :
    endoPaperWindow D q s (pairIndex q k)=endoNormalizedWindow D q s k.1 := by
  unfold endoPaperWindow
  rw [endo_pair_index_block,Nat.add_sub_cancel]

theorem endo_pair_signal_exact (q : ℕ) (k : PairId q) :
    paperSignal (2*q) (pairIndex q k)=printedBlockSignal q k.1 := by
  rcases k with ⟨n,i⟩
  apply printedBlock_signal_matches
  · exact Nat.le_add_right ..
  · change blockEdge (2*q) n+i.val<blockEdge (2*q) (n+1)
    rw [blockEdge_rows]
    simpa [blockPairCount] using i.isLt

def endoTwoFin (r : ℕ) : Fin (2*r) ≃ Fin r × Fin 2 where
  toFun j:= (⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩)
  invFun j:=⟨2*j.1.val+j.2.val,by have:=j.1.isLt;have:=j.2.isLt;omega⟩
  left_inv j:=Fin.ext (by dsimp;omega)
  right_inv j:=by
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · have := j.2.isLt;omega
    · have := j.2.isLt;omega

theorem endo_room_type_pair (A : Bool) (r j : ℕ) (k : Fin 2) :
    endoRoomType A (2*j+k.val) = if A then if k=0 then 0 else 1 else 2 := by
  fin_cases k
  · have h : Even (2*j+0) := ⟨j,by omega⟩
    simp [endoRoomType,h]
  · have h : ¬Even (2*j+1) := by rintro ⟨k,h⟩;omega
    simp [endoRoomType,h]

theorem endo_room_pair_sum (D : ℝ) (q n : ℕ) (A : Bool) (E : ℝ) (C : Fin 3→ℝ) :
    (∑ i : Fin (rows q n) × Fin (2*rows q n), C (endoRoomType A i.2.val)) =
    (blockPairCount q n:ℝ)*(if A then C 0+C 1 else 2*C 2) := by
  rw [Fintype.sum_prod_type]
  have H :
      (∑ j : Fin (2*rows q n),C (endoRoomType A j.val)) =
        (rows q n:ℝ)*(if A then C 0+C 1 else 2*C 2) := by
    rw [←(endoTwoFin (rows q n)).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [endoTwoFin,Equiv.coe_fn_symm_mk]
    simp_rw [endo_room_type_pair A 0]
    simp only [Fin.sum_univ_two]
    cases A <;> simp [Finset.sum_const,nsmul_eq_mul] <;> ring
  simp_rw [H]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,blockPairCount,Nat.cast_pow]
  ring

#print axioms endo_paper_room_excess
#print axioms endo_room_pair_sum
end EndoConnected
