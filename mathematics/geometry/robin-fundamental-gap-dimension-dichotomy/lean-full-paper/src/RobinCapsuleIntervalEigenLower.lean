import RobinCapsuleOddFullBound
import RobinCapsuleRelativeTrial
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1700000
theorem cap_interval_ground_lower {β:ℝ} (hβ:0<β):
    (evenRoot β)^2≤robinEigenvalue (capIntervalBody 1 zero_lt_one) β 0 := by
  by_contra! H
  let K:=capIntervalBody 1 zero_lt_one
  let x:Fin (0+1)→ℝ:=fun _=>1
  have hx:x≠0:=by intro h;have H:=congrFun h (0:Fin 1);norm_num [x] at H
  let E:ℝ:=(robinEigenvalue K β 0+(evenRoot β)^2)/2
  have hE:robinEigenvalue K β 0<E:=by unfold E;linarith
  have hE':E<(evenRoot β)^2:=by unfold E;linarith
  obtain ⟨f',hf',hM',hQ'⟩:=robin_smooth_relative_trial K hβ.le 0 hE
  let g':=smoothCombination f' x
  let p':=fun t:ℝ=>g' (capIntervalCoord.symm t)
  have hg':=smooth_combination_smooth hf' x
  have hp':ContDiff ℝ 1 p':=hg'.comp capIntervalCoord.symm.toContinuousLinearEquiv.contDiff
  have hm':=hM' x hx
  have hq':=hQ' x
  rw [cap_interval_smooth_mass] at hm' hq'
  rw [cap_interval_smooth_form] at hq'
  have HH:=cap_even_scalar_lower hβ hp'
  exact (not_lt_of_ge (HH.trans hq')) (mul_lt_mul_of_pos_right hE' hm')
theorem cap_interval_second_lower {β:ℝ} (hβ:0<β):
    (oddRoot β)^2≤robinEigenvalue (capIntervalBody 1 zero_lt_one) β 1 := by
  by_contra! H
  let K:=capIntervalBody 1 zero_lt_one
  let E:ℝ:=(robinEigenvalue K β 1+(oddRoot β)^2)/2
  have hE:robinEigenvalue K β 1<E:=by unfold E;linarith
  have hE':E<(oddRoot β)^2:=by unfold E;linarith
  obtain ⟨f,hf,hM,hQ⟩:=robin_smooth_relative_trial K hβ.le 1 hE
  let z:=capIntervalCoord.symm 0
  have Hx:∃ x:Fin 2→ℝ,x≠0 ∧ smoothCombination f x z=0:=by
    by_cases h:f 0 z=0 ∧ f 1 z=0
    · let x:Fin 2→ℝ:=fun _=>1
      refine ⟨x,?_,?_⟩
      · intro h;have H:=congrFun h (0:Fin 2);norm_num [x] at H
      · simp [smoothCombination,Fin.sum_univ_two,x,h.1,h.2]
    · let x:Fin 2→ℝ:=![f 1 z,-f 0 z]
      refine ⟨x,?_,?_⟩
      · intro hn
        apply h
        exact ⟨by have H:=congrFun hn (1:Fin 2);simpa [x] using H,by have H:=congrFun hn (0:Fin 2);simpa [x] using H⟩
      · simp [smoothCombination,Fin.sum_univ_two,x]
        ring
  obtain ⟨x,hx,h0⟩:=Hx
  let g:=smoothCombination f x
  let p:=fun t:ℝ=>g (capIntervalCoord.symm t)
  have hg:=smooth_combination_smooth hf x
  have hp:ContDiff ℝ 1 p:=hg.comp capIntervalCoord.symm.toContinuousLinearEquiv.contDiff
  have hm:=hM x hx
  have hq:=hQ x
  rw [cap_interval_smooth_mass] at hm hq
  rw [cap_interval_smooth_form] at hq
  have HH:=cap_odd_scalar_lower hβ hp h0
  exact (not_lt_of_ge (HH.trans hq)) (mul_lt_mul_of_pos_right hE' hm)
#print axioms cap_interval_ground_lower
#print axioms cap_interval_second_lower
end RobinFull
