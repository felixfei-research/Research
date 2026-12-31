import EndoTrigModeDerivative
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1500000

theorem endo_mode_pair_smul {a b : ℝ} (s t : Bool) (k : ℕ×ℕ) (c : ℝ)
    {φ : ℝ×ℝ→ℝ} (hc : Continuous φ) (H : φ=c • endoRectMode a b s t k) (u : EndoRectL2 a b) :
    endoRectPair φ hc u = c*⟪endoModeLp a b s t k,u⟫_ℝ := by
  change ⟪(endo_rect_cont_memLp hc).toLp φ,u⟫_ℝ = _
  have HE : (endo_rect_cont_memLp hc).toLp φ = c • endoModeLp a b s t k := by
    unfold endoModeLp
    rw [←MemLp.toLp_const_smul]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (ae_of_all _ (congrFun H))
  rw [HE,real_inner_smul_left]

theorem endo_neumann_dx_coeff {a b : ℝ} (ha : 0<a) (u : endoRectH1 a b) (i j : ℕ) :
    ⟪endoModeLp a b true false (i,j),endoRectDxMap a b u.val⟫_ℝ =
      -endoFrequency a (Int.ofNat (i+1))*⟪endoModeLp a b false false (i+1,j),endoRectMassMap a b u.val⟫_ℝ := by
  have H := endo_rect_weak_x ha u (endoRectMode a b true false (i,j))
    (endo_rectMode_C1 a b true false _) (fun y => by simp [endoRectMode,endoTrig,endo_sin_edge_zero])
    (fun y => by simp [endoRectMode,endoTrig,endo_sin_edge_end ha])
  change ⟪endoModeLp a b true false (i,j),endoRectDxMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul false false (i+1,j) _ _ (endo_rect_mode_sin_dx a b false i j)] at H
  rw [H,neg_mul]

theorem endo_neumann_dy_coeff {a b : ℝ} (hb : 0<b) (u : endoRectH1 a b) (i j : ℕ) :
    ⟪endoModeLp a b false true (i,j),endoRectDyMap a b u.val⟫_ℝ =
      -endoFrequency b (Int.ofNat (j+1))*⟪endoModeLp a b false false (i,j+1),endoRectMassMap a b u.val⟫_ℝ := by
  have H := endo_rect_weak_y hb u (endoRectMode a b false true (i,j))
    (endo_rectMode_C1 a b false true _) (fun x => by simp [endoRectMode,endoTrig,endo_sin_edge_zero])
    (fun x => by simp [endoRectMode,endoTrig,endo_sin_edge_end hb])
  change ⟪endoModeLp a b false true (i,j),endoRectDyMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul false false (i,j+1) _ _ (endo_rect_mode_sin_dy a b false i j)] at H
  rw [H,neg_mul]

#print axioms endo_mode_pair_smul
#print axioms endo_neumann_dx_coeff
#print axioms endo_neumann_dy_coeff
end EndoConnected
