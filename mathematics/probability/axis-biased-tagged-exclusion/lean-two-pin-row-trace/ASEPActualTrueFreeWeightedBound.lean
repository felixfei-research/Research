import ASEPActualFreeTotalNull
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem referenceFiberLog_pos (n:ℕ) (z:UnitTorus2):0<referenceFiberLog n z:=by
  unfold referenceFiberLog
  apply Real.log_pos
  have h:0≤(n:ℝ)/√((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2):=by positivity
  linarith

theorem physicalMomentumRadius_ae:
    ∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z≠0:=by
  filter_upwards [actualReferencePrincipal_nonzero] with z hz
  exact ne_of_gt (Real.sqrt_pos.2 hz)

theorem actualTrueFreeWeightedBound (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hE:complexExchangeEnergy n g≠⊤):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (freeTupleSymbol z*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2/
       referenceFiberLog n (freeTotalMomentum z)))≤(36000*(n:ℝ≥0∞))*complexExchangeEnergy n g:=by
  have h:=actualFreeWeightedTransfer n hn g hg (physicalLogMultiplier n hn)
  have hleft:(∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (freeTupleSymbol z*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2/
       referenceFiberLog n (freeTotalMomentum z)))=
      ∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (‖physicalLogMultiplier n hn (freeTotalMomentum z)‖^2*
         freeTupleSymbol z*‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2):=by
    apply lintegral_congr_ae
    filter_upwards [freeTotalMomentum_radius_ae n hn] with z hz
    rw [physicalLogMultiplier_nonzero n hn _ hz]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hright:(∫⁻ z:UnitTorus2,ENNReal.ofReal (‖physicalLogMultiplier n hn z‖^2)*
      (∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m))=
      ∫⁻ z:UnitTorus2,(∑' m:ActualTupleMove n,actualTupleMoveMass (actualReferenceFiberOfSpectrum n hn g hg z) m)/
        ENNReal.ofReal (referenceFiberLog n z):=by
    apply lintegral_congr_ae
    filter_upwards [physicalMomentumRadius_ae] with z hz
    rw [physicalLogMultiplier_nonzero n hn _ hz,ENNReal.ofReal_inv_of_pos (referenceFiberLog_pos n z),ENNReal.div_eq_inv_mul]
  rw [hleft]
  exact h.trans (hright.trans_le (actualReferenceWeightedTupleIntegral n hn g hg hE))

theorem actualManuscriptTrueFreeWeighted (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hE:complexExchangeEnergy n g≠⊤):
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal ((∑ i:FreeTupleIndex n,2*(1-Real.cos (actualPrincipalCoord (z i))))*
      ‖freeTupleSpectrum (actualFreeTupleSeq n g hg) z‖^2/referenceFiberLog n (freeTotalMomentum z)))≤
       (36000*(n:ℝ≥0∞))*complexExchangeEnergy n g:=by
  simp_rw [←freeTupleSymbol_principal]
  exact actualTrueFreeWeightedBound n hn g hg hE

#print axioms actualTrueFreeWeightedBound
#print axioms actualManuscriptTrueFreeWeighted
end
end ASEPTwoPin
