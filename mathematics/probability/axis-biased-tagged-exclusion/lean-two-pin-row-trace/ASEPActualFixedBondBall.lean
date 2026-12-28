import ASEPActualBallCoefficientBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualJointMarkedPointBound (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointMarkedBase) (k:Fin 2→ℤ):
    fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) (jointMarkedShift k A.val)≤
      volume (actualMomentumBall δ)*(∑' p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p A.val)):=by
  classical
  by_cases he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
  · let u:=jointMarkedGradientSeq n hn A.val.2 he.2 A.val.1.1 A.val.1.2 g hg
    have hfull:∀ p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p A.val)=ENNReal.ofReal (‖u p‖^2):=by
      intro p;unfold fullMarkedMass
      rw [if_pos ((fullJointMarkedCondition n A.val p).mpr he)]
      unfold markedNorm
      change ENNReal.ofReal (‖g (jointShiftCloud p A.val.2)-g (swapSet (jointShiftSite p A.val.1.1) (jointShiftSite p A.val.1.2) (jointShiftCloud p A.val.2))‖^2)=_
      rw [jointMarkedGradient_val]
    have hp:fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) (jointMarkedShift k A.val)=ENNReal.ofReal (‖actualJointBallProjection δ u k‖^2):=by
      unfold fullMarkedMass
      rw [if_pos ((fullJointMarkedCondition n A.val k).mpr he)]
      unfold markedNorm
      rw [actualBallMarkedGradient]
      rfl
    simp_rw [hfull,hp]
    have hm:volume (actualMomentumBall δ)≠⊤:=measure_ne_top _ _
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable _)]
    have hh:=ENNReal.ofReal_le_ofReal (actualJointBallCoeff_sq δ u k)
    change ENNReal.ofReal (‖actualJointBallProjection δ u k‖^2)≤ENNReal.ofReal ((volume (actualMomentumBall δ)).toReal*(∑' q:Fin 2→ℤ,‖u q‖^2)) at hh
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hm] at hh
    exact hh
  · unfold fullMarkedMass
    rw [if_neg (fun h=>he ((fullJointMarkedCondition n A.val k).mp h))]
    exact zero_le _

def fixedBondBase (a b:Site) (B:Finset Site):JointMarkedBase:=jointMarkedBase ((a,b),B)

theorem fixedBondBase_inj (a b:Site):Function.Injective (fixedBondBase a b):=by
  intro B C he
  have h:jointMarkedCoords ((a,b),B)=jointMarkedCoords ((a,b),C):=Prod.ext he rfl
  exact congrArg Prod.snd ((actualJointMarkedOrbitEquiv.injective h))

theorem actualFixedBondBallLocalization (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (a b:Site):
    (∑' B:Finset Site,fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) ((a,b),B))≤
      volume (actualMomentumBall δ)*complexExchangeEnergy n g:=by
  have h:∀ B:Finset Site,fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) ((a,b),B)≤
      volume (actualMomentumBall δ)*(∑' p:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift p (fixedBondBase a b B).val)):=by
    intro B
    have hh:=actualJointMarkedPointBound n hn δ g hg (fixedBondBase a b B) (jointMarkedOffset ((a,b),B))
    have he:jointMarkedShift (jointMarkedOffset ((a,b),B)) (fixedBondBase a b B).val=((a,b),B):=
      jointMarkedAssemble_coords ((a,b),B)
    rwa [he] at hh
  apply (ENNReal.tsum_le_tsum h).trans
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_left'
  change _≤∑' e:MarkedEdge,fullMarkedMass n g e
  rw [actualJointMarkedOrbitTsum]
  exact ENNReal.tsum_comp_le_tsum_of_injective (fixedBondBase_inj a b) _

#print axioms actualJointMarkedPointBound
#print axioms actualFixedBondBallLocalization
end
end ASEPTwoPin
