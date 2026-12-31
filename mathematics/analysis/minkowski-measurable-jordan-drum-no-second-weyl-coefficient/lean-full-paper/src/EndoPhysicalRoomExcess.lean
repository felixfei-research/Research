import EndoDependentPrintedRooms
import EndoRectRellichTrace
open Set Filter MeasureTheory EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_room_width_ge_one (s : Fin 3) : 1≤roomWidth s := by
  fin_cases s <;> norm_num [roomWidth]

theorem endo_room_graph_bound (s : Fin 3) (u : endoRectH1 (roomWidth s) 1) :
    ‖u‖≤4*(‖endoH1Mass (roomWidth s) 1 u‖+‖endoH1Grad (roomWidth s) 1 u‖) := by
  have ha := room_width_positive s
  have H := endo_rect_H1_trace_estimate ha (by norm_num : 0<(1:ℝ)) (by norm_num : 0<(1:ℝ)) u
  have Hh := endo_rect_graph_norm_identity (roomWidth s) 1 u.val
  have HI : (roomWidth s)⁻¹≤1 := inv_le_one_of_one_le₀ (endo_room_width_ge_one s)
  have HG := endo_grad_norm _ _ u
  have hC : 2*(roomWidth s)⁻¹+2*(1:ℝ)⁻¹+4*(1:ℝ)⁻¹≤8 := by norm_num;linarith
  have HT : ‖endoRectTraceMap (roomWidth s) 1 u.val‖^2≤
      8*‖endoRectMassMap (roomWidth s) 1 u.val‖^2+2*(‖endoRectDxMap (roomWidth s) 1 u.val‖^2+‖endoRectDyMap (roomWidth s) 1 u.val‖^2) :=
    H.trans (by gcongr <;> norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖u.val‖^2≤(4*(‖endoRectMassMap (roomWidth s) 1 u.val‖+‖endoRectGradMap (roomWidth s) 1 u.val‖))^2
  change ‖endoRectGradMap (roomWidth s) 1 u.val‖^2 =
      ‖endoRectDxMap (roomWidth s) 1 u.val‖^2+‖endoRectDyMap (roomWidth s) 1 u.val‖^2 at HG
  nlinarith [mul_nonneg (norm_nonneg (endoRectMassMap (roomWidth s) 1 u.val)) (norm_nonneg (endoRectGradMap (roomWidth s) 1 u.val)),sq_nonneg ‖endoRectMassMap (roomWidth s) 1 u.val‖,sq_nonneg ‖endoRectGradMap (roomWidth s) 1 u.val‖]

def endoPhysicalRoomCount (W : Fin 3→ℕ→Set (ℝ×ℝ)) (n : ℕ) (s : Fin 3) (t : ℝ) : ℕ :=
  endoMixedCount (roomWidth s) 1 t (W s n)

theorem endo_physical_room_excess (W : Fin 3→ℕ→Set (ℝ×ℝ))
    (hW : ∀ s, Tendsto (fun n => endoBoundaryVolume (roomWidth s) 1 (W s n)) atTop (𝓝 0))
    (p : ℕ) :
    ∃ N : ℕ, (∀ j v, 0≤v → 0≤pairExcess (endoPhysicalRoomCount W) p j v ∧ pairExcess (endoPhysicalRoomCount W) p j v≤8*(1+Real.sqrt v)) ∧
    (∀ j≥N, ∀ v, 0≤v → v<1 → pairExcess (endoPhysicalRoomCount W) p j v=0) ∧
    (∀ (k : ℕ→ℕ) (v : ℕ→ℝ) (w : ℝ), Tendsto k atTop atTop → Tendsto v atTop (𝓝 w) →
      0≤w → w∉badEnergies → ∀ᶠ n in atTop, pairExcess (endoPhysicalRoomCount W) p (k n) (v n)=0) := by
  apply endo_dependent_room_excess_controls (fun s=>endoBoundaryVolume (roomWidth s) 1)
    (fun s=>endoH1Mass (roomWidth s) 1) (fun s=>endoH1Grad (roomWidth s) 1)
    (fun s=>endoH1Trace (roomWidth s) 1)
    (fun s=>endo_rect_rellichTrace (room_width_positive s) (by norm_num)) 4 (by norm_num) endo_room_graph_bound W hW
    (endoPhysicalRoomCount W) ?_ ?_ ?_ p
  · intro s t d
    have H := endo_rect_empty_admissible (room_width_positive s) (by norm_num : 0<(1:ℝ)) (E:=t) d
    rw [endo_modeFinset_DD (room_width_positive s) (by norm_num : 0<(1:ℝ)),div_one] at H
    rw [card_modes] at H
    exact H
  · intro n s t d
    exact endo_mixed_count_exact (room_width_positive s) (by norm_num) _ _
  · intro n s t
    have H := endo_mixed_count_neumann (a:=roomWidth s) (b:=1) (E:=t) (W s n)
    rw [endo_modeFinset_NN (room_width_positive s) (by norm_num : 0<(1:ℝ)),div_one] at H
    exact H

#print axioms endo_room_graph_bound
#print axioms endo_physical_room_excess
end EndoConnected
