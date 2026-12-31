import EndoUniqueTileExterior
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem endo_passage_normalized_window_localization {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : PassageId q) (z : Plane)
    (hz : z∈Icc (0:ℝ) 1 ×ˢ Icc 0 1) (hi : z∉Ioo (0:ℝ) 1 ×ˢ Ioo 0 1)
    (hU : endoAffinePlacement (passX D q A k) (passY D q A k) (passSide D q k) z∈assembledDomain D q A) :
    z∈endoPassageWindow k := by
  by_contra hw
  let p:=endoAffinePlacement (passX D q A k) (passY D q A k) (passSide D q k) z
  have hr := actual_passSide_pos D q k
  have hp : p∈closedPassAt D q A k := by
    unfold closedPassAt
    simpa only [mul_one] using (endo_affine_closedRect (x:=passX D q A k) (y:=passY D q A k) (a:=1) (b:=1) hr z).mpr hz
  have hpi : p∉openPassAt D q A k := by
    unfold openPassAt
    simpa only [mul_one] using fun h=>hi ((endo_affine_openRect (x:=passX D q A k) (y:=passY D q A k) (a:=1) (b:=1) hr z).mp h)
  have htip : p≠terminalPoint D q := by
    intro H
    have HH : p∈assembledBlock D q k.1 (A k.1) := by
      rw [endo_assembled_block_tiles]
      exact mem_iUnion.mpr ⟨.inr k.2,hp⟩
    exact tip_not_block hd hD q hq k.1 (A k.1) (H ▸ HH)
  apply endo_unique_tile_exterior hd hD q hq A (.inr k) htip hpi _ hU
  apply endo_strict_address_unique
  · rcases k with ⟨n,(⟨i,j⟩|i|u)⟩
    · change p.1∈band (majorCut D q) (2*n)
      unfold band majorCut
      rw [alt_even,alt_odd]
      exact horizontal_strict_block_x D q n (A n) i j hp
    · change p.1∈band (majorCut D q) (2*n)
      unfold band majorCut
      rw [alt_even,alt_odd]
      exact vertical_strict_block_x D q n (A n) i hp
    · change p.1∈band (majorCut D q) (2*n+1)
      unfold band majorCut
      rw [alt_odd,show 2*n+1+1=2*(n+1) by omega,alt_even,origin_succ]
      have hZ : z.1∈Ioo (0:ℝ) 1 := by
        have H : ¬(z.1=0 ∨ z.1=1) := hw
        exact ⟨lt_of_le_of_ne hz.1.1 (Ne.symm (fun h=>H (Or.inl h))),
          lt_of_le_of_ne hz.1.2 (fun h=>H (Or.inr h))⟩
      change originX D q n+boxX D q n<originX D q n+boxX D q n+interGap D q n*z.1 ∧ _
      constructor
      · linarith [mul_pos (show 0 < interGap D q n from hr) hZ.1]
      · change originX D q n+boxX D q n+interGap D q n*z.1<originX D q n+boxX D q n+interGap D q n
        linarith [mul_lt_mul_of_pos_left hZ.2 (show 0 < interGap D q n from hr)]
  · intro he
    rcases k with ⟨n,(⟨i,j⟩|i|u)⟩
    · simp only [tileAddr,show 2*n/2=n by omega]
      unfold band minorX minorY
      rw [alt_odd,show 2*j.val+1+1=2*(j.val+1) by omega,alt_even,alt_even,alt_odd,colX_succ]
      have hZ : z.1∈Ioo (0:ℝ) 1 := by
        have H : ¬(z.1=0 ∨ z.1=1) := hw
        exact ⟨lt_of_le_of_ne hz.1.1 (Ne.symm (fun h=>H (Or.inl h))),
          lt_of_le_of_ne hz.1.2 (fun h=>H (Or.inr h))⟩
      refine ⟨?_,?_⟩
      · change colX D q n (A n) j.val+EndoJordan.roomWidth D q n (A n) j.val <
          colX D q n (A n) j.val+EndoJordan.roomWidth D q n (A n) j.val+gap D q n*z.1 ∧ _
        constructor
        · linarith [mul_pos (gap_pos D q n) hZ.1]
        · change colX D q n (A n) j.val+EndoJordan.roomWidth D q n (A n) j.val+gap D q n*z.1 <
            colX D q n (A n) j.val+EndoJordan.roomWidth D q n (A n) j.val+gap D q n
          linarith [mul_lt_mul_of_pos_left hZ.2 (gap_pos D q n)]
      · have hG:=gap_lt_radius D q n
        have hY := hp.2
        change rowY D q n i.val+(radius D q n-gap D q n)/2≤p.2 ∧
          p.2≤rowY D q n i.val+(radius D q n-gap D q n)/2+gap D q n at hY
        exact ⟨by linarith [hY.1],by linarith [hY.2]⟩
    · simp only [tileAddr,show 2*n/2=n by omega]
      unfold band minorX minorY
      rw [show (0:ℕ)=2*0 by rfl,alt_even,show 2*0+1=2*0+1 by rfl,alt_odd,
        alt_odd,show 2*i.val+1+1=2*(i.val+1) by omega,alt_even,roomY_next,
        show colX D q n (A n) 0=originX D q n by simp [colX]]
      have hZ : z.2∈Ioo (0:ℝ) 1 := by
        have H : ¬(z.2=0 ∨ z.2=1) := hw
        exact ⟨lt_of_le_of_ne hz.2.1 (Ne.symm (fun h=>H (Or.inl h))),
          lt_of_le_of_ne hz.2.2 (fun h=>H (Or.inr h))⟩
      refine ⟨?_,?_⟩
      · have hG:=roomWidth_gt_gap D q n (A n) 0
        have hX := hp.1
        change originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2≤p.1 ∧
          p.1≤originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2+gap D q n at hX
        exact ⟨by linarith [hX.1],by linarith [hX.2]⟩
      · change rowY D q n i.val+radius D q n<rowY D q n i.val+radius D q n+gap D q n*z.2 ∧ _
        constructor
        · linarith [mul_pos (gap_pos D q n) hZ.1]
        · change rowY D q n i.val+radius D q n+gap D q n*z.2 <
            rowY D q n i.val+radius D q n+gap D q n
          linarith [mul_lt_mul_of_pos_left hZ.2 (gap_pos D q n)]
    · change (2*n+1)%2=0 at he
      omega

#print axioms endo_passage_normalized_window_localization
end EndoConnected
