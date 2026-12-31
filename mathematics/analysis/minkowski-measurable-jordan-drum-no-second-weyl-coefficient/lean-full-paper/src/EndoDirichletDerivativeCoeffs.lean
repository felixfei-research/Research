import EndoDirichletModeDerivative
import EndoRectWeakBoundary
import EndoNeumannDerivativeCoeffs
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000

def EndoDirX {a b : ℝ} (u : endoRectH1 a b) : Prop :=
  endoLpRestrict (endo_v0_le a b) (endoRectTraceMap a b u.val)=0 ∧
  endoLpRestrict (endo_va_le a b) (endoRectTraceMap a b u.val)=0
def EndoDirY {a b : ℝ} (u : endoRectH1 a b) : Prop :=
  endoLpRestrict (endo_h0_le a b) (endoRectTraceMap a b u.val)=0 ∧
  endoLpRestrict (endo_hb_le a b) (endoRectTraceMap a b u.val)=0

theorem endo_dirichlet_dx_coeff {a b : ℝ} (ha : 0<a) (u : endoRectH1 a b) (hu : EndoDirX u)
    (t : Bool) (i j : ℕ) :
    ⟪endoModeLp a b false t (i+1,j),endoRectDxMap a b u.val⟫_ℝ =
      endoFrequency a (Int.ofNat (i+1))*⟪endoModeLp a b true t (i,j),endoRectMassMap a b u.val⟫_ℝ := by
  have H := endo_rect_trace_zero_x ha u (endoRectMode a b false t (i+1,j))
    (endo_rectMode_C1 a b false t _) hu.1 hu.2
  change ⟪endoModeLp a b false t (i+1,j),endoRectDxMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul true t (i,j) _ _ (endo_rect_mode_cos_dx_succ a b t i j)] at H
  rw [H,neg_mul,neg_neg]

theorem endo_dirichlet_dy_coeff {a b : ℝ} (hb : 0<b) (u : endoRectH1 a b) (hu : EndoDirY u)
    (s : Bool) (i j : ℕ) :
    ⟪endoModeLp a b s false (i,j+1),endoRectDyMap a b u.val⟫_ℝ =
      endoFrequency b (Int.ofNat (j+1))*⟪endoModeLp a b s true (i,j),endoRectMassMap a b u.val⟫_ℝ := by
  have H := endo_rect_trace_zero_y hb u (endoRectMode a b s false (i,j+1))
    (endo_rectMode_C1 a b s false _) hu.1 hu.2
  change ⟪endoModeLp a b s false (i,j+1),endoRectDyMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul s true (i,j) _ _ (endo_rect_mode_cos_dy_succ a b s i j)] at H
  rw [H,neg_mul,neg_neg]

theorem endo_dirichlet_dx_zero {a b : ℝ} (ha : 0<a) (u : endoRectH1 a b) (hu : EndoDirX u)
    (t : Bool) (j : ℕ) :
    ⟪endoModeLp a b false t (0,j),endoRectDxMap a b u.val⟫_ℝ=0 := by
  have H := endo_rect_trace_zero_x ha u (endoRectMode a b false t (0,j))
    (endo_rectMode_C1 a b false t _) hu.1 hu.2
  change ⟪endoModeLp a b false t (0,j),endoRectDxMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul true t (0,j) 0 _ (by rw [endo_rect_mode_cos_dx_zero,zero_smul])] at H
  simpa using H

theorem endo_dirichlet_dy_zero {a b : ℝ} (hb : 0<b) (u : endoRectH1 a b) (hu : EndoDirY u)
    (s : Bool) (i : ℕ) :
    ⟪endoModeLp a b s false (i,0),endoRectDyMap a b u.val⟫_ℝ=0 := by
  have H := endo_rect_trace_zero_y hb u (endoRectMode a b s false (i,0))
    (endo_rectMode_C1 a b s false _) hu.1 hu.2
  change ⟪endoModeLp a b s false (i,0),endoRectDyMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul s true (i,0) 0 _ (by rw [endo_rect_mode_cos_dy_zero,zero_smul])] at H
  simpa using H

theorem endo_neumann_dx_coeff_general {a b : ℝ} (ha : 0<a) (u : endoRectH1 a b) (t : Bool) (i j : ℕ) :
    ⟪endoModeLp a b true t (i,j),endoRectDxMap a b u.val⟫_ℝ =
      -endoFrequency a (Int.ofNat (i+1))*⟪endoModeLp a b false t (i+1,j),endoRectMassMap a b u.val⟫_ℝ := by
  have H := endo_rect_weak_x ha u (endoRectMode a b true t (i,j))
    (endo_rectMode_C1 a b true t _) (fun y => by simp [endoRectMode,endoTrig,endo_sin_edge_zero])
    (fun y => by simp [endoRectMode,endoTrig,endo_sin_edge_end ha])
  change ⟪endoModeLp a b true t (i,j),endoRectDxMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul false t (i+1,j) _ _ (endo_rect_mode_sin_dx a b t i j)] at H
  rw [H,neg_mul]

theorem endo_neumann_dy_coeff_general {a b : ℝ} (hb : 0<b) (u : endoRectH1 a b) (s : Bool) (i j : ℕ) :
    ⟪endoModeLp a b s true (i,j),endoRectDyMap a b u.val⟫_ℝ =
      -endoFrequency b (Int.ofNat (j+1))*⟪endoModeLp a b s false (i,j+1),endoRectMassMap a b u.val⟫_ℝ := by
  have H := endo_rect_weak_y hb u (endoRectMode a b s true (i,j))
    (endo_rectMode_C1 a b s true _) (fun x => by simp [endoRectMode,endoTrig,endo_sin_edge_zero])
    (fun x => by simp [endoRectMode,endoTrig,endo_sin_edge_end hb])
  change ⟪endoModeLp a b s true (i,j),endoRectDyMap a b u.val⟫_ℝ =
    -endoRectPair _ _ (endoRectMassMap a b u.val) at H
  rw [endo_mode_pair_smul s false (i,j+1) _ _ (endo_rect_mode_sin_dy a b s i j)] at H
  rw [H,neg_mul]
#print axioms endo_dirichlet_dx_coeff
#print axioms endo_dirichlet_dy_coeff
#print axioms endo_dirichlet_dx_zero
#print axioms endo_dirichlet_dy_zero
#print axioms endo_neumann_dx_coeff_general
#print axioms endo_neumann_dy_coeff_general
end EndoConnected
