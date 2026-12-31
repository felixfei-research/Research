import EndoPlacedTrial
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000

theorem endo_global_lower_count {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    {E : ℝ} (hE : 0≤E) :
    (∑' k : TileId q,((endoTileDirModes D q E k).card:ℝ))≤endoActualCount hd hD q E := by
  classical
  let S := (endo_tile_count_finite hd hD q hE).toFinset
  let I := Σ k : S, (endoTileDirModes D q E k.val)
  let e := Fintype.equivFin I
  let d := Fintype.card I
  let f : Fin d→TileId q × (ℕ×ℕ) := fun i=>((e.symm i).1.val,(e.symm i).2.val)
  have hf : Function.Injective f := by
    intro i j H
    apply e.symm.injective
    have H1 : (e.symm i).1=(e.symm j).1 := Subtype.ext (congrArg Prod.fst H)
    have H2 : (e.symm i).2.val=(e.symm j).2.val := congrArg Prod.snd H
    generalize ha : e.symm i=x at H1 H2 ⊢
    generalize hb : e.symm j=y at H1 H2 ⊢
    rcases x with ⟨a,b⟩
    rcases y with ⟨a',b'⟩
    dsimp at H1 H2
    subst a'
    congr
    exact Subtype.ext H2
  have H := endo_placed_trial D q (printedBlockSignal q) E d f hf
    (fun i=>endo_tile_dir_mode_energy D q E (e.symm i).1.val (e.symm i).2.val (e.symm i).2.property)
  have hC := (endo_actual_count_exact hd hD q hq E d).mpr H
  have hS : (∑' k : TileId q,((endoTileDirModes D q E k).card:ℝ))=d := by
    rw [tsum_eq_sum (s:=S)]
    · unfold d I
      rw [Fintype.card_sigma,Nat.cast_sum]
      simp only [Fintype.card_coe]
      exact (Finset.sum_coe_sort S (fun k=>((endoTileDirModes D q E k).card:ℝ))).symm
    · intro k hk
      have hz : endoTileMixedCount D q E k=0 := by
        by_contra h
        exact hk (by simpa [S] using h)
      exact Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero (hz ▸ endo_tile_dir_modes_le D q E k))
  rw [hS]
  exact Nat.cast_le.mpr hC

#print axioms endo_global_lower_count
end EndoConnected
