import ASEPActualTwoPinUnrestrictedWeightedPointwise
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : IsProbabilityMeasure twoPinHaar:=by unfold twoPinHaar;infer_instance

theorem actualUnrestrictedTwoPinTrace (m:ℕ) (a b:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    let G:=actualFreeTupleSeq m (pinSlice a (pinSlice b g))
      (pinSlice_l2 (pinSlice b g) a (pinSlice_l2 g b hg))
    (∑' k:FreeTupleIndex m→ℤ,ENNReal.ofReal (‖G k‖^2))≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*Real.log (2+((m+2:ℕ):ℝ)))*
        ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g):=by
  intro G
  let V:=freeTupleSpectrum (actualFreeTupleSeq (m+2) g hg)
  let k:=jointIndexEquiv.symm a
  let l:=jointIndexEquiv.symm b
  let v:=freeTupleSpectrum G
  rw [←freeSpectrumNormIntegral G]
  have hnorm:∀ᵐ z:FreeTupleTorus m ∂volume,‖v z‖^2=(((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ))*‖freeTwoPinPartialSpectrum k l V z‖^2:=by
    change ∀ᵐ z:FreeTupleTorus m ∂volume,‖freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a (pinSlice b g)) (pinSlice_l2 (pinSlice b g) a (pinSlice_l2 g b hg))) z‖^2=_
    rw [actualTwoFreePinSlice_spectrum m g hg a b]
    filter_upwards [Lp.coeFn_smul (↑(Real.sqrt (((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ))):ℂ) (freeTwoPinPartialLp k l V),(freeTwoPinPartial_memLp k l V).coeFn_toLp] with z h1 h2
    rw [h1,Pi.smul_apply,smul_eq_mul]
    change freeTwoPinPartialLp k l V z=freeTwoPinPartialSpectrum k l V z at h2
    rw [h2,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  have hpoint:=actualTwoPinUnrestrictedWeightedPointwise m k l g hg
  have hpt:∀ᵐ z:FreeTupleTorus m ∂volume,ENNReal.ofReal (‖v z‖^2)≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*Real.log (2+((m+2:ℕ):ℝ)))*
        (∫⁻ qr:TwoPinTorus,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum V (z,qr)‖^2) ∂twoPinHaar):=by
    filter_upwards [hnorm,hpoint] with z h1 h2
    rw [h1,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,mul_assoc (((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞))]
    exact mul_le_mul_left' h2 _
  apply le_trans (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (by finiteness),actualTwoPinWeightedIntegral]
  exact mul_le_mul_left' (actualTrueFreeWeightedBound _ (by omega) g hg hE) _

theorem actualUnrestrictedTwoPinCloudTrace (m:ℕ) (a b:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    homogeneousSqMass m (pinSlice a (pinSlice b g))≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*Real.log (2+((m+2:ℕ):ℝ)))*
        ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g):=by
  rw [←freeTupleExtensionMass]
  exact actualUnrestrictedTwoPinTrace m a b g hg hE

#print axioms actualUnrestrictedTwoPinTrace
#print axioms actualUnrestrictedTwoPinCloudTrace
end
end ASEPTwoPin
