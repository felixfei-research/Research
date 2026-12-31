import SemidiskGroundExistence
import EndoRectEnergyMinmax
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem dir_mode_freq_positive {a:ℝ} (ha:0<a) (n:ℕ) : 0<endoModeFreq a true n := by
  unfold endoModeFreq endoTrigIndex endoFrequency
  simp only [if_true,Int.cast_natCast,Int.cast_add,Int.cast_one]
  positivity

theorem grad_ne_zero {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (u:H10 Ω)
    (hm:mass Ω u≠0) : grad Ω u≠0 := by
  intro hg
  obtain ⟨x,y,a,b,ha,hb,hs⟩:=bounded_rect hb
  let v:=enclosedRectMap ha hb hs u
  have hvM : ‖endoH1Mass a b v‖=‖mass Ω u‖ := enclosed_mass_norm ho.measurableSet hs u
  have hM : endoH1Mass a b v≠0 := by
    intro H
    rw [H,norm_zero] at hvM
    exact hm (norm_eq_zero.mp hvM.symm)
  have hTrace : endoRectTraceMap a b v.val=0 := rfl
  have hBC : EndoModeBC true true v := by
    constructor <;> intro H <;> constructor <;> change endoLpRestrict _ (endoRectTraceMap a b v.val)=0 <;> rw [hTrace,map_zero]
  have hzero : ∀ k∈endoModeFinset a b true true 0,endoMassCoeff true true v k=0 := by
    intro k hk
    have H:endoModeEigenvalue a b true true k≤0:=(endo_modeFinset_mem ha hb true true k).mp hk
    unfold endoModeEigenvalue at H
    nlinarith [sq_pos_of_pos (dir_mode_freq_positive ha k.1),sq_nonneg (endoModeFreq b true k.2)]
  have H:=endo_low_modes_obstruction ha hb true true v hBC hM hzero
  rw [zero_mul,endo_grad_norm] at H
  have hdx : endoRectDxMap a b v.val=0 := by
    change (1:ℝ) • endoAffinePullback (show (0:ℝ)<1 by norm_num) x y a b (endoGradComponent 0 (grad Ω u))=0
    rw [hg,map_zero,map_zero,smul_zero]
  have hdy : endoRectDyMap a b v.val=0 := by
    change (1:ℝ) • endoAffinePullback (show (0:ℝ)<1 by norm_num) x y a b (endoGradComponent 1 (grad Ω u))=0
    rw [hg,map_zero,map_zero,smul_zero]
  rw [hdx,hdy,norm_zero] at H
  norm_num at H

theorem firstLambda_positive {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    0<firstLambda Ω := by
  obtain ⟨u,hm,hg,_⟩:=ground_exists_weak ho hb hn
  have hM:mass Ω u≠0 := by intro H;rw [H,norm_zero] at hm;norm_num at hm
  rw [←hg]
  exact sq_pos_of_pos (norm_pos_iff.mpr (grad_ne_zero ho hb u hM))

#print axioms grad_ne_zero
#print axioms firstLambda_positive
end SemidiskPhysical
