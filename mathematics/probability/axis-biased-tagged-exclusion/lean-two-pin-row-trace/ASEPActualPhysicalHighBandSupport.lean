import ASEPActualPhysicalOnePinHighLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualHighBandMassSupport (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (δ:ℝ)
    (h:∀ A:JointDegreeRep n,∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      jointMomentumSpectrum (physicalJointSeq n g hg A) z=0):
    ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)=0:=by
  letI:Countable (JointDegreeRep n):=Function.Injective.countable (f:=fun A:JointDegreeRep n=>A.val.val.val) (fun a b he=>Subtype.ext (Subtype.ext (Subtype.ext he)))
  filter_upwards [ae_all_iff.mpr h] with z hz hδ
  unfold actualFiberMass actualReferenceFiberOfSpectrum
  have he:∀ A:JointDegreeRep n,actualCovariantFiber n hn (fun p=>mFourier (-p) z)
      (fun A=>jointMomentumSpectrum (physicalJointSeq n g hg A) z) A.val.val.val=jointMomentumSpectrum (physicalJointSeq n g hg A) z:=by
    intro A;exact actualCovariantFiber_rep n hn _ _ (by simp [mFourier_zero]) A
  simp_rw [he,fun A=>hz A hδ]
  simp

theorem actualOnePinHighFourierLog (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (δ:ℝ) (hδ:0<δ) (hE:complexExchangeEnergy n g≠⊤)
    (h:∀ A:JointDegreeRep n,∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      jointMomentumSpectrum (physicalJointSeq n g hg A) z=0) (x:Site):
    (∑' B:Finset Site,if B.card=n∧x∈B then ENNReal.ofReal (‖g B‖^2) else 0)≤
      ENNReal.ofReal (40*Real.log (2+(n:ℝ)/δ))*complexExchangeEnergy n g:=
  actualOnePinHighLog n hn g hg δ hδ hE (actualHighBandMassSupport n hn g hg δ h) x

#print axioms actualOnePinHighFourierLog
end
end ASEPTwoPin
