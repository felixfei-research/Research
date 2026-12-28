import ASEPActualAnchorOrbitBallProjection
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def maskedPinSlice (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if b∈B then pinSlice a g B else 0

theorem maskedPinSlice_l2 (a b:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖maskedPinSlice a b g B‖^2:=by
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ (pinSlice_l2 g a hg)
  intro B
  unfold maskedPinSlice
  split_ifs
  · exact le_rfl
  · simp

theorem maskedPinSlice_mass (m:ℕ) (a b:Site) (g:Finset Site→ℂ):
    homogeneousSqMass m (maskedPinSlice a b g)≤complexPinMass (m+1) g a b:=by
  apply le_trans _ (incidentPart_le_pin m g a b)
  unfold homogeneousSqMass
  apply ENNReal.tsum_le_tsum
  intro B
  by_cases hB:B.card=m <;> by_cases ha:a∈B <;> by_cases hb:b∈B <;>
    simp [hB,ha,hb,maskedPinSlice,pinSlice,incidentPart]

theorem actualMaskedLowParentPinTrace (m:ℕ) (hm:0<m) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (a b:Site) (hab:a≠b) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hcard:∀ B,B.card≠m+1→g B=0):
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ (maskedPinSlice a b g) (maskedPinSlice_l2 a b g hg))≤
      12*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2)*complexExchangeEnergy (m+1) g:=by
  have h:=actualAnchorLowParentProjection m hm δ b (maskedPinSlice a b g) (maskedPinSlice_l2 a b g hg)
    (fun B hb=>by unfold maskedPinSlice;rw [if_neg hb])
  have ht:=actualComplexTwoPinL2 (m+1) g hcard hg a b hab
  simp only [Nat.add_sub_cancel] at ht
  have ha:volume (actualMomentumBall δ)≤ENNReal.ofReal (δ^2):=by
    apply (actualBall_area_bound δ hδ.le (by linarith [Real.two_le_pi])).trans
    rw [←ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h:δ/Real.pi≤δ:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
    exact (sq_le_sq₀ (by positivity) hδ.le).2 h
  apply h.trans
  apply le_trans (mul_le_mul' (mul_le_mul_left' ha _) ((maskedPinSlice_mass m a b g).trans ht))
  ring_nf
  exact le_rfl

#print axioms maskedPinSlice_mass
#print axioms actualMaskedLowParentPinTrace
end
end ASEPTwoPin
