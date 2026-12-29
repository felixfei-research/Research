import ASEPActualPalmBallisticCrossGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticAdjointCommonPinPairBound (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (anchor:Site) (u b:GlobalCloudL2) (hb:∀C,C.card≠n+1→b C=0):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let Z:=fun f:GlobalCloudL2=>actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v f
    ENNReal.ofReal (‖actualCommonPinDriftPair n ρ v anchor H b (actualReferenceVecL2 b)‖)≤
      (Z u)^(1/2:ℝ)*(Z (actualPinSliceVec anchor b (actualReferenceVecL2 b)))^(1/2:ℝ):=by
  intro H Z
  let D:=actualPalmMergedOrdinaryDriftCloud ρ v H
  let G:=actualPinSliceVec anchor b (actualReferenceVecL2 b)
  have hH:∀C,C.card≠n→H C=0:=actualBallisticTestHomogeneous n hn lam t w α ρ hlam ht hα v u
  have he:=actualPalmCommonPinMergedPair n ρ v anchor H b hH hb
  change actualCylinderCoefficientInner b (actualPinCreation anchor D)=actualCommonPinDriftPair n ρ v anchor H b (actualReferenceVecL2 b) at he
  rw [actualPinCreationCoefficientAdjoint anchor _ _ (actualReferenceVecL2 D) (actualReferenceVecL2 b)] at he
  change actualCylinderCoefficientInner G D=_ at he
  rw [←actualGlobalCloudInnerExact] at he
  rw [←he,←inner_conj_symm]
  simp only [Complex.norm_conj]
  exact actualBallisticCrossGlobal n hn lam t w α ρ hlam ht hα v u G

#print axioms actualBallisticAdjointCommonPinPairBound
end
end ASEPTwoPin
