import ASEPActualPhysicalOnePinMarginal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiberGap (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (z:UnitTorus2):
    ENNReal.ofReal (4/Real.pi^2*(physicalMomentumRadius z)^2)*
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)≤
      2*(n:ℝ≥0∞)*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z):=by
  let K:ℝ×ℝ:=(-actualPrincipalCoord (z 0),-actualPrincipalCoord (z 1))
  let u:=fun A:JointDegreeRep n=>jointMomentumSpectrum (physicalJointSeq n g hg A) z
  let f:=actualReferenceFiberOfSpectrum n hn g hg z
  have hf:f=actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u:=by
    unfold f actualReferenceFiberOfSpectrum
    simp_rw [negativeJointPhysicalCharacter];rfl
  have hK0:|K.1|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have hK1:|K.2|≤Real.pi:=by dsimp [K];rw [abs_neg];exact actualPrincipalCoord_abs _
  have h:=actualPhysicalFiberEuclideanGap n hn K u hK0 hK1
  rw [←actualCovariantFiber_mass n hn (fun p=>mFourier p (realToUnitTorus K)) u (by simp [mFourier_zero]),←hf] at h
  have hsq:(physicalMomentumRadius z)^2=K.1^2+K.2^2:=by
    unfold physicalMomentumRadius K
    rw [Real.sq_sqrt (by positivity)];simp
  rw [hsq]
  exact h

theorem actualHighBandMass (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (δ:ℝ) (hδ:0<δ)
    (hband:∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)=0):
    ENNReal.ofReal (δ^2)*homogeneousSqMass n g≤(8*(n:ℝ≥0∞))*complexExchangeEnergy n g:=by
  have hp:∀ᵐ z:UnitTorus2 ∂volume,ENNReal.ofReal (δ^2)*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)≤
      (8*(n:ℝ≥0∞))*actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn g hg z):=by
    filter_upwards [hband] with z hz
    by_cases h:physicalMomentumRadius z<δ
    · rw [hz h,mul_zero];exact zero_le _
    · have hh:=actualReferenceFiberGap n hn g hg z
      have hr:δ^2≤physicalMomentumRadius z^2:=by nlinarith [not_lt.mp h,Real.sqrt_nonneg ((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2)]
      have hc:δ^2≤4*(4/Real.pi^2*physicalMomentumRadius z^2):=by
        have hpi:Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
        have hpos:0<Real.pi^2:=by positivity
        have hh:δ^2*Real.pi^2≤16*physicalMomentumRadius z^2:=by
          calc
            _ ≤ δ^2*16:=mul_le_mul_of_nonneg_left hpi (sq_nonneg _)
            _ ≤ _:=by nlinarith [not_lt.mp h,Real.sqrt_nonneg ((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2)]
        calc
          _ ≤ (16*physicalMomentumRadius z^2)/Real.pi^2:=(le_div_iff₀ hpos).2 hh
          _ = _:=by ring
      calc
        _ ≤ ENNReal.ofReal (4*(4/Real.pi^2*physicalMomentumRadius z^2))*actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z):=
          mul_le_mul_right' (ENNReal.ofReal_le_ofReal hc) _
        _ = 4*(ENNReal.ofReal (4/Real.pi^2*physicalMomentumRadius z^2)*
            actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)):=by rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
        _ ≤ _ :=by simpa only [←mul_assoc,show (4:ℝ≥0∞)*2=8 by norm_num] using mul_le_mul_left' hh 4
  have hi:=lintegral_mono_ae hp
  rw [lintegral_const_mul' (ENNReal.ofReal (δ^2)) _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' (8*(n:ℝ≥0∞)) _ (by finiteness),actualReferenceMassDirectIntegral,actualReferenceEnergyDirectIntegral] at hi
  exact hi

#print axioms actualReferenceFiberGap
#print axioms actualHighBandMass
end
end ASEPTwoPin
