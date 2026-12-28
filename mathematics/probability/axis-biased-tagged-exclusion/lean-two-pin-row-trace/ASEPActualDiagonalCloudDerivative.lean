import ASEPActualLowParentPinTranslation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDiagonalCloudDifference (p:Fin 2→ℤ) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  g (jointShiftCloud (-p) B)-g B

theorem actualJointShiftCloudInjective (p:Fin 2→ℤ):Function.Injective (jointShiftCloud p):=by
  intro B C he
  have h:=congrArg (jointShiftCloud (-p)) he
  simpa only [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero'] using h

theorem actualDiagonalCloudDifference_l2 (p:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualDiagonalCloudDifference p g B‖^2:=by
  have hs:=hg.comp_injective (actualJointShiftCloudInjective (-p))
  apply ((hs.add hg).mul_left 2).of_nonneg_of_le (fun _=>sq_nonneg _) _
  intro B
  unfold actualDiagonalCloudDifference
  have ht:=norm_sub_le (g (jointShiftCloud (-p) B)) (g B)
  have hh:‖g (jointShiftCloud (-p) B)-g B‖^2≤(‖g (jointShiftCloud (-p) B)‖+‖g B‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  simp only [Function.comp_def]
  nlinarith [sq_nonneg (‖g (jointShiftCloud (-p) B)‖-‖g B‖)]

theorem actualFreeDiagonalCloudDifference (m:ℕ) (p:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualFreeTupleSeq m (actualDiagonalCloudDifference p g) (actualDiagonalCloudDifference_l2 p g hg)=
      freeTupleShift (freeDiagonalIndex p) (actualFreeTupleSeq m g hg)-actualFreeTupleSeq m g hg:=by
  apply lp.ext;funext k
  rw [lp.coeFn_sub,Pi.sub_apply,freeTupleShift_val]
  change tupleZeroExtension (actualDiagonalCloudDifference p g) (freeTupleIndexEquiv m k)=
    tupleZeroExtension g (freeTupleIndexEquiv m (k-freeDiagonalIndex p))-tupleZeroExtension g (freeTupleIndexEquiv m k)
  rw [show k-freeDiagonalIndex p=k+freeDiagonalIndex (-p) by funext i;simp [freeDiagonalIndex,sub_eq_add_neg],freeTupleIndexEquiv_shift]
  let x:=freeTupleIndexEquiv m k
  change tupleZeroExtension (actualDiagonalCloudDifference p g) x=tupleZeroExtension g (tupleJointShift (-p) x)-tupleZeroExtension g x
  unfold tupleZeroExtension actualDiagonalCloudDifference
  by_cases hx:Function.Injective x
  · rw [if_pos hx,if_pos ((tupleJointShift_inj_iff (-p) x).2 hx),tupleCloud_jointShift,if_pos hx]
    ring
  · rw [if_neg hx,if_neg (fun h=>hx ((tupleJointShift_inj_iff (-p) x).1 h))]
    simp [hx]

theorem actualFreeDiagonalCloudDifferenceSpectrum (m:ℕ) (p:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (freeTupleSpectrum (actualFreeTupleSeq m (actualDiagonalCloudDifference p g) (actualDiagonalCloudDifference_l2 p g hg)):FreeTupleTorus m→ℂ)=ᵐ[volume]
      fun z=>(mFourier (freeDiagonalIndex p) z-1)*freeTupleSpectrum (actualFreeTupleSeq m g hg) z:=by
  rw [actualFreeDiagonalCloudDifference]
  exact freeTupleDifferenceSpectrum _ _

#print axioms actualFreeDiagonalCloudDifference
#print axioms actualFreeDiagonalCloudDifferenceSpectrum
end
end ASEPTwoPin
