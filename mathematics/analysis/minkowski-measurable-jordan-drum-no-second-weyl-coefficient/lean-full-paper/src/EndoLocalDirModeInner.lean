import EndoPlacedInner
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000

theorem endo_dir_mode_dx (a b : ℝ) (i j : ℕ) :
    endoRectDxMap a b (endoModeJet a b true true (i,j)).val =
      endoModeFreq a true i • endoModeLp a b false true (i+1,j) := by
  apply Lp.ext
  let C := endo_rect_actual_partial_cont (endo_rectMode_C1 a b true true (i,j)) (1,0)
  change ((endo_rect_cont_memLp C).toLp _) =ᶠ[ae (endoRectVolume a b)] ↑(endoModeFreq a true i • endoModeLp a b false true (i+1,j))
  filter_upwards [(endo_rect_cont_memLp C).coeFn_toLp,Lp.coeFn_smul (endoModeFreq a true i) (endoModeLp a b false true (i+1,j)),
    (endo_rect_cont_memLp (endo_rectMode_cont a b false true (i+1,j))).coeFn_toLp] with z hz h1 h2
  rw [hz,h1]
  change _ = endoModeFreq a true i * endoModeLp a b false true (i+1,j) z
  rw [show endoModeLp a b false true (i+1,j) z=_ from h2]
  exact congrFun (endo_rect_mode_sin_dx a b true i j) z

theorem endo_dir_mode_dy (a b : ℝ) (i j : ℕ) :
    endoRectDyMap a b (endoModeJet a b true true (i,j)).val =
      endoModeFreq b true j • endoModeLp a b true false (i,j+1) := by
  apply Lp.ext
  let C := endo_rect_actual_partial_cont (endo_rectMode_C1 a b true true (i,j)) (0,1)
  change ((endo_rect_cont_memLp C).toLp _) =ᶠ[ae (endoRectVolume a b)] ↑(endoModeFreq b true j • endoModeLp a b true false (i,j+1))
  filter_upwards [(endo_rect_cont_memLp C).coeFn_toLp,Lp.coeFn_smul (endoModeFreq b true j) (endoModeLp a b true false (i,j+1)),
    (endo_rect_cont_memLp (endo_rectMode_cont a b true false (i,j+1))).coeFn_toLp] with z hz h1 h2
  rw [hz,h1]
  change _ = endoModeFreq b true j * endoModeLp a b true false (i,j+1) z
  rw [show endoModeLp a b true false (i,j+1) z=_ from h2]
  exact congrFun (endo_rect_mode_sin_dy a b true i j) z

theorem endo_dir_mode_inner {a b : ℝ} (ha : 0<a) (hb : 0<b) (i j : ℕ×ℕ) :
    ⟪(endoRectPhysicalMap a b (endoModeJet a b true true i).val).fst,
      (endoRectPhysicalMap a b (endoModeJet a b true true j).val).fst⟫_ℝ=(if i=j then 1 else 0) ∧
    ⟪(endoRectPhysicalMap a b (endoModeJet a b true true i).val).snd,
      (endoRectPhysicalMap a b (endoModeJet a b true true j).val).snd⟫_ℝ=(if i=j then endoModeEigenvalue a b true true i else 0) := by
  classical
  constructor
  · exact endo_rectMode_inner ha hb true true i j
  · rcases i with ⟨i1,i2⟩
    rcases j with ⟨j1,j2⟩
    rw [WithLp.prod_inner_apply]
    change ⟪endoRectDxMap a b (endoModeJet a b true true (i1,i2)).val,endoRectDxMap a b (endoModeJet a b true true (j1,j2)).val⟫_ℝ+
      ⟪endoRectDyMap a b (endoModeJet a b true true (i1,i2)).val,endoRectDyMap a b (endoModeJet a b true true (j1,j2)).val⟫_ℝ=_
    rw [endo_dir_mode_dx,endo_dir_mode_dx,endo_dir_mode_dy,endo_dir_mode_dy]
    simp only [real_inner_smul_left,real_inner_smul_right,endo_rectMode_inner ha hb,Prod.mk.injEq,Nat.add_right_cancel_iff]
    by_cases H : i1=j1 ∧ i2=j2
    · obtain ⟨rfl,rfl⟩:=H
      simp [endoModeEigenvalue];ring
    · simp [H]
#print axioms endo_dir_mode_dx
#print axioms endo_dir_mode_dy
#print axioms endo_dir_mode_inner
end EndoConnected
