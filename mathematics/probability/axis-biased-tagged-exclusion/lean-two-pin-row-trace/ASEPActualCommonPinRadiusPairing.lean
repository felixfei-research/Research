import ASEPActualCommonPinGreenPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def parentRadiusLog {m:ℕ} (z:FreeTupleTorus m):ℝ:=
  Real.log (2+((m+1:ℕ):ℝ)/physicalMomentumRadius (freeTotalMomentum z))

theorem parentGreenLog_radius {m:ℕ} (z:FreeTupleTorus m)
    (hR:0<physicalMomentumRadius (freeTotalMomentum z)):
    parentGreenLog z≤4*parentRadiusLog z:=by
  let R:=physicalMomentumRadius (freeTotalMomentum z)
  let n:ℝ:=((m+1:ℕ):ℝ)
  let E:=freeTupleSymbol z
  have hn:0<n:=by positivity
  have hgap:=actualParentFreeSymbolGap m (m+1) (by omega) (by omega) z
  have hE:0<E:=(div_pos (sq_pos_of_pos hR) (by positivity:0<4*n)).trans_le hgap
  have hbound:n/E≤4*n^2/R^2:=by
    have h:n/E≤n/(R^2/(4*n)):=by gcongr
    have he:n/(R^2/(4*n))=4*n^2/R^2:=by field_simp
    rwa [he] at h
  change Real.log (2+n/E)≤4*Real.log (2+n/R)
  apply (Real.log_le_log (by positivity) (by linarith : 2+n/E≤2+4*n^2/R^2)).trans
  have h1:Real.log (2+4*n^2/R^2)≤2*Real.log (2+2*n/R):=by
    rw [show 2*Real.log (2+2*n/R)=Real.log ((2+2*n/R)^2) by rw [Real.log_pow];norm_num]
    apply Real.log_le_log (by positivity)
    rw [←show (2*n/R)^2=4*n^2/R^2 by ring]
    nlinarith [show 0≤2*n/R by positivity]
  have h2:Real.log (2+2*n/R)≤2*Real.log (2+n/R):=by
    rw [show 2*Real.log (2+n/R)=Real.log ((2+n/R)^2) by rw [Real.log_pow];norm_num]
    apply Real.log_le_log (by positivity)
    rw [show 2*n/R=2*(n/R) by ring]
    nlinarith [show 0≤n/R by positivity,sq_nonneg (n/R)]
  linarith

theorem parentDriftGreenLog_radius_weight {m:ℕ} (ρ:ℝ) (v:Fin 2→ℝ) (z:FreeTupleTorus m):
    (parentDriftMultiplier ρ v z)^2*(parentGreenLog z)^2≤
      16*(parentDriftMultiplier ρ v z)^2*(parentRadiusLog z)^2:=by
  by_cases hR:0<physicalMomentumRadius (freeTotalMomentum z)
  · have h:=parentGreenLog_radius z hR
    have hs:(parentGreenLog z)^2≤(4*parentRadiusLog z)^2:=
      (sq_le_sq₀ (parentGreenLog_pos z).le ((parentGreenLog_pos z).le.trans h)).2 h
    have hh:=mul_le_mul_of_nonneg_left hs (sq_nonneg (parentDriftMultiplier ρ v z))
    nlinarith
  · have hzero:physicalMomentumRadius (freeTotalMomentum z)=0:=le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
    have hd:=parentDriftMultiplier_radius m ρ v z
    rw [hzero,mul_zero] at hd
    have hz:parentDriftMultiplier ρ v z=0:=abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))
    simp [hz]

theorem actualCommonPinRadiusPairing (m:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (f:FreeTupleL2 m) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let G:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg))
    ENNReal.ofReal (‖inner ℂ G (parentDriftLp m ρ v f)‖^2)≤
      (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*(parentRadiusLog z)^2*‖f z‖^2))*
       (16*((m+1:ℕ):ℝ≥0∞)*16*((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)):=by
  intro G
  apply (actualCommonPinGreenPairing m ρ v a f g hg hE).trans
  have h:(∫⁻ z:FreeTupleTorus m,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*(parentGreenLog z)^2*‖f z‖^2))≤
    16*(∫⁻ z:FreeTupleTorus m,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*(parentRadiusLog z)^2*‖f z‖^2)):=by
    rw [←lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro z
    calc
      _≤ENNReal.ofReal (16*((parentDriftMultiplier ρ v z)^2*(parentRadiusLog z)^2*‖f z‖^2)):=by
        apply ENNReal.ofReal_le_ofReal
        have hh:=mul_le_mul_of_nonneg_right (parentDriftGreenLog_radius_weight ρ v z) (sq_nonneg (‖f z‖))
        nlinarith
      _=_:=by rw [ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ))];norm_num
  apply le_trans (mul_le_mul_right' h _)
  ring_nf
  exact le_refl (_:ℝ≥0∞)

#print axioms parentGreenLog_radius
#print axioms actualCommonPinRadiusPairing
end
end ASEPTwoPin
