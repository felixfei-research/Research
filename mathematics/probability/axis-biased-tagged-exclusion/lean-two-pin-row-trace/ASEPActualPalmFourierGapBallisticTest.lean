import ASEPActualPalmFourierGapFiber
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualJointOrbitDegreeRestrictionExact (n:ℕ) (f:GlobalCloudL2) (A:JointDegreeRep n):
    physicalJointSeq n (actualCloudDegreeLpRestriction f n) (actualReferenceVecL2 _) A=
      physicalJointSeq n f (actualReferenceVecL2 f) A:=by
  apply lp.ext
  funext q
  change actualCloudDegreeRestriction f n (jointPhysicalShift A q)=f (jointPhysicalShift A q)
  have h:(jointPhysicalShift A q).card=n:=by unfold jointPhysicalShift;rw [verticalShiftCloud_card,horizontalShiftCloud_card];exact A.val.property
  simp [actualCloudDegreeRestriction,h]

theorem actualPalmFourierGapHomogeneousMem (m n:ℕ) (hn:0<n) (hnm:n≤m) (δ:ℝ)
    (f:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0)
    (hg:∀A:JointDegreeRep n,ballSpectrum δ (jointMomentumSpectrum (physicalJointSeq n f (actualReferenceVecL2 f) A))=0):
    f∈actualPalmFiniteFourierGapSubmodule m δ:=by
  apply (actualPalmFiniteFourierGapSubmoduleMem m δ f).mpr
  refine ⟨fun B hB=>hf B (by omega),?_⟩
  intro k A
  by_cases he:k+1=n
  · subst n;exact hg A
  · have hz:physicalJointSeq (k+1) f (actualReferenceVecL2 f) A=0:=by
      apply lp.ext;funext q
      change f (jointPhysicalShift A q)=0
      apply hf
      have h:(jointPhysicalShift A q).card=k+1:=by unfold jointPhysicalShift;rw [verticalShiftCloud_card,horizontalShiftCloud_card];exact A.val.property
      rw [h];exact he
    rw [hz]
    change actualTorusBallSpectrumLinear δ (mFourierBasis.repr.symm (0:JointOrbitSeq))=0
    rw [map_zero,map_zero]

theorem actualPalmFiniteFourierGapBallisticTestMem (D:Finset ℕ) (m:ℕ) (hm:∀k∈D,k+1≤m)
    (δ lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α)
    (v:Fin 2→ℝ) (f:GlobalCloudL2) (hf:f∈actualPalmFiniteFourierGapSubmodule m δ):
    let u:=fun n=>actualCloudDegreeLpRestriction f n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    actualFiniteHomogeneousTestSum D H∈actualPalmFiniteFourierGapSubmodule m δ:=by
  intro u x t w ht H
  unfold actualFiniteHomogeneousTestSum
  apply Submodule.sum_mem
  intro k hk
  have hH:∀B,B.card≠k+1→H k B=0:=actualBallisticTestHomogeneous (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
  apply actualPalmFourierGapHomogeneousMem m (k+1) (by omega) (hm k hk) δ (H k) hH
  apply actualBallisticTestFiberGap (k+1) (by omega) δ lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
  intro A
  change ballSpectrum δ (jointMomentumSpectrum (physicalJointSeq (k+1) (actualCloudDegreeLpRestriction f (k+1)) (actualReferenceVecL2 _) A))=0
  rw [actualJointOrbitDegreeRestrictionExact]
  exact ((actualPalmFiniteFourierGapSubmoduleMem m δ f).mp hf).2 k A

#print axioms actualJointOrbitDegreeRestrictionExact
#print axioms actualPalmFourierGapHomogeneousMem
#print axioms actualPalmFiniteFourierGapBallisticTestMem
end
end ASEPTwoPin
