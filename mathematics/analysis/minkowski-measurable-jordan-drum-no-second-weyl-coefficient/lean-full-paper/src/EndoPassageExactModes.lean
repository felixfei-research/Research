import EndoPhysicalRoomExcess
import EndoPassageSpectrum
open Set Filter MeasureTheory EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoPassageModeShift : (ℕ×ℕ) ↪ ℕ×ℕ where
  toFun k:=(k.1+1,k.2)
  inj' := by rintro ⟨i,j⟩ ⟨k,l⟩ h;cases h;rfl

theorem endo_passage_mode_finset {a E : ℝ} (ha : 0<a) :
    (endoModeFinset a a true false E).map endoPassageModeShift =
      windowSquareModes (Real.pi/a) E := by
  ext k
  rcases k with ⟨i,j⟩
  cases i with
  | zero =>
    simp [endoPassageModeShift,windowSquareModes,interiorModes,xModes,plusPlus,axisX]
  | succ i =>
    have H : (i+1,j)∈(endoModeFinset a a true false E).map endoPassageModeShift ↔
        (i,j)∈endoModeFinset a a true false E := by
      change endoPassageModeShift (i,j)∈_ ↔ _
      exact Finset.mem_map' _
    rw [H,endo_modeFinset_mem ha ha]
    simp only [endoModeEigenvalue,endo_modeFreq_formula]
    cases j with
    | zero =>
      norm_num only [if_true,Bool.false_eq_true,if_false,Nat.cast_zero,add_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0)]
      rw [←xModes_mem (div_pos Real.pi_pos ha)]
      simp [windowSquareModes,interiorModes,plusPlus]
    | succ j =>
      have HH : (i+1,j+1)∈interiorModes (Real.pi/a) (Real.pi/a) E ↔
          (i,j)∈rectModes (Real.pi/a) (Real.pi/a) E := by
        change plusPlus (i,j)∈_ ↔ _
        exact Finset.mem_map' _
      have HE := mem_rectModes (a:=Real.pi/a) (b:=Real.pi/a) (v:=E) (div_pos Real.pi_pos ha) (div_pos Real.pi_pos ha) (i,j)
      rw [←HH] at HE
      simp only [windowSquareModes,Finset.mem_union]
      rw [HE]
      simp [rectEigen,xModes,axisX,Nat.cast_succ]

theorem endo_passage_count_actual {a E : ℝ} (ha : 0<a) (d : ℕ) :
    d≤(windowSquareModes (Real.pi/a) E).card ↔ EndoRectAdmissible a a true false E d := by
  rw [←endo_passage_mode_finset ha,Finset.card_map,endo_rect_count_exact ha ha]

#print axioms endo_passage_mode_finset
#print axioms endo_passage_count_actual
end EndoConnected
