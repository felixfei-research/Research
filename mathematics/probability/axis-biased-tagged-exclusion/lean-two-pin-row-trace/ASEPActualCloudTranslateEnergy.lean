import ASEPActualLowReverseConveyorOutput
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualJointMarkedShiftEquiv (p:Fin 2→ℤ):MarkedEdge≃MarkedEdge:=
  ⟨jointMarkedShift p,jointMarkedShift (-p),
    by intro e;rw [jointMarkedShift_add,add_neg_cancel,jointMarkedShift_zero],
    by intro e;rw [jointMarkedShift_add,neg_add_cancel,jointMarkedShift_zero]⟩

theorem actualCloudTranslateEnergy (n:ℕ) (p:Fin 2→ℤ) (g:Finset Site→ℂ):
    complexExchangeEnergy n (actualDiagonalCloudTranslate p g)=complexExchangeEnergy n g:=by
  classical
  unfold complexExchangeEnergy
  conv_rhs=>rw [←(actualJointMarkedShiftEquiv (-p)).tsum_eq]
  apply tsum_congr
  intro e
  change (if neighbor e.1.1 e.1.2∧e.2.card=n then
    ENNReal.ofReal (‖g (jointShiftCloud (-p) e.2)-g (jointShiftCloud (-p) (swapSet e.1.1 e.1.2 e.2))‖^2) else 0)=
    if neighbor (jointMarkedShift (-p) e).1.1 (jointMarkedShift (-p) e).1.2∧(jointMarkedShift (-p) e).2.card=n then
    ENNReal.ofReal (‖g (jointMarkedShift (-p) e).2-g (swapSet (jointMarkedShift (-p) e).1.1 (jointMarkedShift (-p) e).1.2 (jointMarkedShift (-p) e).2)‖^2) else 0
  by_cases h:neighbor e.1.1 e.1.2∧e.2.card=n
  · rw [if_pos h,if_pos ((fullJointMarkedCondition n e (-p)).2 h),jointShiftCloud_swap]
    rfl
  · rw [if_neg h,if_neg (fun hh=>h ((fullJointMarkedCondition n e (-p)).1 hh))]

#print axioms actualCloudTranslateEnergy
end
end ASEPTwoPin
