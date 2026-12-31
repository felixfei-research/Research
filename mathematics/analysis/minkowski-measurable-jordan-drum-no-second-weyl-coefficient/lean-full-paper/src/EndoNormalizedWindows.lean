import EndoBoundaryWindows
import EndoWindowLocalization
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoWindowRadius (n : ℕ) : ℝ := Real.exp (-(n:ℝ))
def endoWindowX (s : Fin 3) (n : ℕ) : Set ℝ :=
  Icc (roomWidth s/2-endoWindowRadius n) (roomWidth s/2+endoWindowRadius n)
def endoWindowY (D : ℝ) (q n : ℕ) : Set ℝ :=
  Icc (1/2-endoWindowRadius n) (1/2+endoWindowRadius n) ∪
  Icc (EndoJordan.radius D q (n+1)/(2*EndoJordan.radius D q n)-endoWindowRadius n)
    (EndoJordan.radius D q (n+1)/(2*EndoJordan.radius D q n)+endoWindowRadius n)
def endoNormalizedWindow (D : ℝ) (q : ℕ) (s : Fin 3) (n : ℕ) : Set (ℝ×ℝ) :=
  endoSideWindow (roomWidth s) 1 (endoWindowX s n) (endoWindowY D q n)

theorem endo_window_radius_pos (n : ℕ) : 0<endoWindowRadius n := Real.exp_pos _

theorem endo_window_radius_tendsto : Tendsto endoWindowRadius atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

theorem endo_interval_window_volume (c : ℝ) (n : ℕ) :
    volume (Icc (c-endoWindowRadius n) (c+endoWindowRadius n))=ENNReal.ofReal (2*endoWindowRadius n) := by
  rw [Real.volume_Icc]
  congr 1 <;> ring

theorem endo_normalized_window_tendsto (D : ℝ) (q : ℕ) (s : Fin 3) :
    Tendsto (fun n => endoBoundaryVolume (roomWidth s) 1 (endoNormalizedWindow D q s n)) atTop (𝓝 0) := by
  have H n : endoBoundaryVolume (roomWidth s) 1 (endoNormalizedWindow D q s n) ≤
      ENNReal.ofReal (2*endoWindowRadius n)+ENNReal.ofReal (2*endoWindowRadius n)+
      (ENNReal.ofReal (2*endoWindowRadius n)+ENNReal.ofReal (2*endoWindowRadius n))+
      (ENNReal.ofReal (2*endoWindowRadius n)+ENNReal.ofReal (2*endoWindowRadius n)) := by
    have HA := endo_sideWindow_volume (a:=roomWidth s) (b:=1)
      (X:=endoWindowX s n) (Y:=endoWindowY D q n) measurableSet_Icc (measurableSet_Icc.union measurableSet_Icc)
    have HY : volume (endoWindowY D q n)≤ENNReal.ofReal (2*endoWindowRadius n)+ENNReal.ofReal (2*endoWindowRadius n) := by
      unfold endoWindowY
      exact (measure_union_le _ _).trans (by rw [endo_interval_window_volume,endo_interval_window_volume])
    have HX : volume (endoWindowX s n)=ENNReal.ofReal (2*endoWindowRadius n) := endo_interval_window_volume _ _
    unfold endoNormalizedWindow
    rw [HX] at HA
    apply HA.trans
    calc
      _ ≤ _ := add_le_add (add_le_add (add_le_add HY HY) le_rfl) le_rfl
      _ = _ := by ac_rfl
  have hT : Tendsto (fun n=>ENNReal.ofReal (2*endoWindowRadius n)) atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul endo_window_radius_tendsto : Tendsto (fun n=>2*endoWindowRadius n) atTop (𝓝 (2*0)))
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using H
  have h' := ((hT.add hT).add (hT.add hT)).add (hT.add hT)
  simp only [add_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>bot_le) H

#print axioms endo_normalized_window_tendsto
end EndoConnected
