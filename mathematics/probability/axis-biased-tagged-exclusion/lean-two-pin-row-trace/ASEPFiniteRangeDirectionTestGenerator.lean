import ASEPFiniteRangeRelativeExpectationSupport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeDirectionTestPairGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (f g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (z:Site) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    asepFiniteRangeDirectionTestSum V z (actualCylinderEval ρ s V g) η (fun a=>star (actualCylinderEval ρ s V f η)*a)=
      star (actualCylinderEval ρ s V f η)*actualCylinderEval ρ s (asepFiniteRangeCylinderSupport {z} V)
        (asepFiniteRangeCylinderGenerator ρ {z} (fun _=>1) V g) η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let G:=actualCylinderEval ρ s V g
  have H:=congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 {z} (fun _=>1)
    (actualPalmBulkAffectedSites V) V g hg (fun _ _=>Finset.Subset.rfl)) η
  change asepFiniteRangeFiniteLocalGenerator {z} (fun _=>1) (actualPalmBulkAffectedSites V) G η=_ at H
  rw [←H]
  rw [congrFun (asepFiniteRangeFiniteLocalGeneratorBranches {z} (fun _=>1) (actualPalmBulkAffectedSites V) V G
    (actualPalmCylinderEvalObservableSupport ρ s V g)) η]
  unfold asepFiniteRangeDirectionTestSum
  simp only [Finset.sum_singleton,Finset.inter_self,Complex.ofReal_one,one_mul,←asepFiniteRangeArrowBranchDifference,Finset.mul_sum,mul_add]
  rfl

#print axioms asepFiniteRangeDirectionTestPairGenerator
end
end ASEPTwoPin
