import ASEPActualPalmBallisticDriftOrbit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberMergedDrift (n:ℕ) (hn:0<n) (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2):
    ∀ᵐ z:UnitTorus2 ∂volume,∀B:Finset Site,
      actualReferenceFiberOfSpectrum n hn (actualPalmMergedOrdinaryDriftCloud ρ v u) (actualReferenceVecL2 _) z B=
      Complex.I*(actualReferenceFiberDrift ρ v z:ℂ)*actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z B:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  filter_upwards [ae_all_iff.mpr (actualPhysicalOrbitMergedDriftSpectrum n ρ v u)] with z hz B
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  split_ifs with hB
  · dsimp only
    rw [hz]
    ring
  · simp

theorem actualReferenceFiberBoundedMultiplier (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:GlobalCloudL2):
    ∀ᵐ z:UnitTorus2 ∂volume,∀B:Finset Site,
      actualReferenceFiberOfSpectrum n hn (actualFixedCutoffLp n hn p hp hb u) (actualReferenceVecL2 _) z B=
        (p z:ℂ)*actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z B:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  filter_upwards [ae_all_iff.mpr (actualPhysicalBoundedSpectrum_ae n hn p hp hb u (actualReferenceVecL2 u))] with z hz B
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  split_ifs with hB
  · dsimp only [actualFixedCutoffLp,actualCloudPack]
    rw [hz]
    ring
  · simp

theorem actualReferenceFiberScale (n:ℕ) (hn:0<n) (c:ℂ) (u:GlobalCloudL2):
    ∀ᵐ z:UnitTorus2 ∂volume,∀B:Finset Site,
      actualReferenceFiberOfSpectrum n hn (c • u:GlobalCloudL2) (actualReferenceVecL2 _) z B=
        c*actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z B:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  have H (A:JointDegreeRep n):physicalJointSeq n (c • u:GlobalCloudL2) (actualReferenceVecL2 _) A=
      c • physicalJointSeq n u (actualReferenceVecL2 u) A:=by
    apply lp.ext;funext p
    calc
      _=(c • u:GlobalCloudL2) (jointPhysicalShift A p):=rfl
      _=c*u (jointPhysicalShift A p):=by rw [lp.coeFn_smul];rfl
      _=_:=by rw [lp.coeFn_smul];rfl
  have H1 (A:JointDegreeRep n):∀ᵐ z:UnitTorus2 ∂volume,jointMomentumSpectrum (physicalJointSeq n (c • u:GlobalCloudL2) (actualReferenceVecL2 _) A) z=
      c*jointMomentumSpectrum (physicalJointSeq n u (actualReferenceVecL2 u) A) z:=by
    rw [H]
    unfold jointMomentumSpectrum
    rw [map_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [ae_all_iff.mpr H1] with z hz B
  unfold actualReferenceFiberOfSpectrum actualCovariantFiber
  split_ifs with hB
  · dsimp only
    rw [hz]
    ring
  · simp

#print axioms actualReferenceFiberMergedDrift
#print axioms actualReferenceFiberBoundedMultiplier
#print axioms actualReferenceFiberScale
end
end ASEPTwoPin
