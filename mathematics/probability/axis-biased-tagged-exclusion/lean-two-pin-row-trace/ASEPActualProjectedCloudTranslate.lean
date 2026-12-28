import ASEPActualLowConveyorOutput
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDiagonalCloudTranslate (p:Fin 2→ℤ) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g (jointShiftCloud (-p) B)

theorem actualDiagonalCloudTranslate_l2 (p:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualDiagonalCloudTranslate p g B‖^2:=
  hg.comp_injective (actualJointShiftCloudInjective (-p))

theorem actualFreeDiagonalCloudTranslate (m:ℕ) (p:Fin 2→ℤ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualFreeTupleSeq m (actualDiagonalCloudTranslate p g) (actualDiagonalCloudTranslate_l2 p g hg)=
      freeTupleShift (freeDiagonalIndex p) (actualFreeTupleSeq m g hg):=by
  apply lp.ext;funext k
  rw [freeTupleShift_val]
  change tupleZeroExtension (actualDiagonalCloudTranslate p g) (freeTupleIndexEquiv m k)=
    tupleZeroExtension g (freeTupleIndexEquiv m (k-freeDiagonalIndex p))
  rw [show k-freeDiagonalIndex p=k+freeDiagonalIndex (-p) by funext i;simp [freeDiagonalIndex,sub_eq_add_neg],freeTupleIndexEquiv_shift]
  let x:=freeTupleIndexEquiv m k
  change tupleZeroExtension (actualDiagonalCloudTranslate p g) x=tupleZeroExtension g (tupleJointShift (-p) x)
  unfold tupleZeroExtension actualDiagonalCloudTranslate
  by_cases hx:Function.Injective x
  · rw [if_pos hx,if_pos ((tupleJointShift_inj_iff (-p) x).2 hx),tupleCloud_jointShift]
  · rw [if_neg hx,if_neg (fun h=>hx ((tupleJointShift_inj_iff (-p) x).1 h))]

theorem actualProjectedCloudTranslateMass (m:ℕ) (hm:0<m) (δ:ℝ) (p:Fin 2→ℤ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ (actualDiagonalCloudTranslate p g) (actualDiagonalCloudTranslate_l2 p g hg))=
      homogeneousSqMass m (actualPhysicalBallProjection m hm δ g hg):=by
  rw [←actualFreeSpectrumMass m _ (actualPhysicalBallL2 m hm δ _ _),←actualFreeSpectrumMass m _ (actualPhysicalBallL2 m hm δ g hg)]
  apply lintegral_congr_ae
  filter_upwards [actualFreeBallExactMultiplier m hm δ (actualDiagonalCloudTranslate p g) (actualDiagonalCloudTranslate_l2 p g hg),actualFreeBallExactMultiplier m hm δ g hg,
    freeTupleDiagonalFourier p (actualFreeTupleSeq m g hg)] with z hz1 hz2 hz3
  rw [hz1,hz2]
  split_ifs
  · rw [actualFreeDiagonalCloudTranslate m p g hg,hz3,norm_mul,mFourier_point_norm,one_mul]
  · rfl

#print axioms actualFreeDiagonalCloudTranslate
#print axioms actualProjectedCloudTranslateMass
end
end ASEPTwoPin
