import ASEPActualPalmConveyorRaisePhysicalGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1500000

def actualCommonParentHighHalfWeight (n:ℕ) (ε:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (2*((n+1:ℕ):ℝ)*Real.log (2+(n:ℝ)/ε)/ε)*(36000*(n:ℝ≥0∞))

theorem actualCommonParentHighHalfShift (n:ℕ) (hn:0<n) (ε:ℝ) (hε:0<ε) (j:Fin 2)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hE:complexExchangeEnergy n u≠⊤):
    let U:=actualPhysicalHighProjection n hn ε u hu
    let F:=freeTupleSpectrum (actualFreeTupleSeq n U (actualPhysicalHighProjectionL2 n hn ε u hu))
    (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (parentHalfShift j z*‖F z‖^2))≤
      4*actualCommonParentHighHalfWeight n ε*complexExchangeEnergy n u:=by
  intro U F
  have hU:=actualPhysicalHighProjectionL2 n hn ε u hu
  have hUE:=actualHighProjectionEnergyBound n hn ε u hu
  have hUfin:complexExchangeEnergy n U≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hE) hUE
  let K:=2*((n+1:ℕ):ℝ)*Real.log (2+(n:ℝ)/ε)/ε
  have hK:0≤K:=by
    have hn0:0≤(n:ℝ)/ε:=by positivity
    have hlog0:0≤Real.log (2+(n:ℝ)/ε):=Real.log_nonneg (by linarith)
    unfold K
    positivity
  have hpt:∀ᵐ z:FreeTupleTorus n ∂volume,ENNReal.ofReal (parentHalfShift j z*‖F z‖^2)≤
      ENNReal.ofReal K*ENNReal.ofReal (freeTupleSymbol z*‖F z‖^2/referenceFiberLog n (freeTotalMomentum z)):=by
    filter_upwards [actualFreeHighSupport n hn ε u hu] with z hz
    by_cases h:physicalMomentumRadius (freeTotalMomentum z)<ε
    · have he:F z=0:=hz h
      rw [he];simp
    · let R:=physicalMomentumRadius (freeTotalMomentum z)
      have hR:ε≤R:=le_of_not_gt h
      have hR0:0<R:=hε.trans_le hR
      have hgap:=actualParentFreeSymbolGap n (n+1) (by omega) (by omega) z
      change R^2/(4*((n+1:ℕ):ℝ))≤freeTupleSymbol z at hgap
      have hhalf:parentHalfShift j z≤R/2:=actualHalfShift_axis_le (freeTotalMomentum z) j
      have hlog:referenceFiberLog n (freeTotalMomentum z)≤Real.log (2+(n:ℝ)/ε):=by
        unfold referenceFiberLog
        change Real.log (2+(n:ℝ)/R)≤_
        exact Real.log_le_log (by positivity) (by gcongr)
      have hlog0:=referenceFiberLog_pos n (freeTotalMomentum z)
      have hp:parentHalfShift j z≤K*(freeTupleSymbol z/referenceFiberLog n (freeTotalMomentum z)):=by
        have hc:0<((n+1:ℕ):ℝ):=by positivity
        apply le_trans hhalf
        unfold K
        have hA: R/2≤(2*((n+1:ℕ):ℝ)*Real.log (2+(n:ℝ)/ε)/ε)*(R^2/(4*((n+1:ℕ):ℝ))/referenceFiberLog n (freeTotalMomentum z)):=by
          have hle:ε*referenceFiberLog n (freeTotalMomentum z)≤R*Real.log (2+(n:ℝ)/ε):=mul_le_mul hR hlog hlog0.le hR0.le
          have heq: (2*((n+1:ℕ):ℝ)*Real.log (2+(n:ℝ)/ε)/ε)*(R^2/(4*((n+1:ℕ):ℝ)))/referenceFiberLog n (freeTotalMomentum z)=(R/2)*(R*Real.log (2+(n:ℝ)/ε))/(ε*referenceFiberLog n (freeTotalMomentum z)):=by
            field_simp
            <;> ring
          rw [←mul_div_assoc,heq]
          apply (le_div_iff₀ (by positivity:0<ε*referenceFiberLog n (freeTotalMomentum z))).2
          exact mul_le_mul_of_nonneg_left hle (by positivity)
        -- use the explicit algebraic cancellation
        exact hA.trans (by gcongr)
      rw [←ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      have hh:=mul_le_mul_of_nonneg_right hp (sq_nonneg (‖F z‖))
      convert hh using 1 <;> ring
  apply (lintegral_mono_ae hpt).trans
  rw [lintegral_const_mul' _ _ (by finiteness)]
  apply (mul_le_mul_left' (actualTrueFreeWeightedBound n hn U hU hUfin) _).trans
  apply (mul_le_mul_left' (mul_le_mul_left' hUE _) _).trans_eq
  unfold K actualCommonParentHighHalfWeight
  ring

#print axioms actualCommonParentHighHalfShift
end
end ASEPTwoPin
