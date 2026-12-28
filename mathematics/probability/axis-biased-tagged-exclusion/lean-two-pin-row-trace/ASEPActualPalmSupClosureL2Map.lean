import ASEPActualPalmSupCylinderCoefficientLinear
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmCylinderSupInclusion : actualPalmCylinderSubmodule→L[ℂ]actualPalmCylinderSupClosure:=
  (Submodule.inclusion actualPalmCylinderSubmodule.le_topologicalClosure).mkContinuous 1 (fun F=>by rw [one_mul];rfl)

theorem actualPalmCylinderSupInclusionIsometry:Isometry actualPalmCylinderSupInclusion:=by
  intro F G
  rfl

theorem actualPalmCylinderSupInclusionDense:DenseRange actualPalmCylinderSupInclusion:=by
  apply Metric.denseRange_iff.mpr
  intro F ε hε
  have hFc:(F:ActualPalmBoundedObservable)∈closure (↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable):=by
    simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using F.property
  obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hFc ε hε
  exact ⟨⟨G,hG⟩,hFG⟩

def actualPalmSupCylinderCoefficientContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):actualPalmCylinderSubmodule→L[ℂ]GlobalCloudL2:=
  (actualPalmSupCylinderCoefficientLinear ρ hρ hρ1).mkContinuous 1
    (fun F=>by simpa only [one_mul] using actualPalmSupCylinderCoeffNormBound ρ hρ hρ1 F)

def actualPalmSupClosureL2Map (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):actualPalmCylinderSupClosure→L[ℂ]GlobalCloudL2:=
  (actualPalmSupCylinderCoefficientContinuous ρ hρ hρ1).extend actualPalmCylinderSupInclusion
    actualPalmCylinderSupInclusionDense actualPalmCylinderSupInclusionIsometry.isUniformInducing

theorem actualPalmSupClosureL2MapCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule):
    actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmCylinderSupInclusion F)=actualPalmSupCylinderCoeffLp ρ hρ hρ1 F:=
  ContinuousLinearMap.extend_eq _ _ _ _ F

theorem actualPalmSupClosureL2MapContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    ‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖≤‖F‖:=by
  refine actualPalmCylinderSupInclusionDense.induction_on (p:=fun G=>‖actualPalmSupClosureL2Map ρ hρ hρ1 G‖≤‖G‖) F ?_ ?_
  · exact isClosed_le ((actualPalmSupClosureL2Map ρ hρ hρ1).continuous.norm) continuous_norm
  · intro G
    rw [actualPalmSupClosureL2MapCylinder]
    exact actualPalmSupCylinderCoeffNormBound ρ hρ hρ1 G

#print axioms actualPalmSupClosureL2MapCylinder
#print axioms actualPalmSupClosureL2MapContract
end
end ASEPTwoPin
