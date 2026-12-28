import ASEPActualPinSeparatedPointwise
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPinSeparatedIntegral (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let u:=actualPhysicalBallProjection (m+1) (by omega) δ g hg
    let v:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a (actualPhysicalBallL2 (m+1) (by omega) δ g hg)))
    (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (separatedParentScale δ z*‖v z‖^2))≤
      (m+1:ℕ)*(ENNReal.ofReal (80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ)))*
        ((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g):=by
  intro u v
  let hu:=actualPhysicalBallL2 (m+1) (by omega) δ g hg
  let V:=freeTupleSpectrum (actualFreeTupleSeq (m+1) u hu)
  let k:=jointIndexEquiv.symm a
  have hnorm:∀ᵐ z:FreeTupleTorus m ∂volume,‖v z‖^2=((m+1:ℕ):ℝ)*‖freePinPartialSpectrum k V z‖^2:=by
    change ∀ᵐ z:FreeTupleTorus m ∂volume,‖freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a hu)) z‖^2=_
    rw [actualFreePinSlice_spectrum m u hu a]
    filter_upwards [Lp.coeFn_smul (↑(Real.sqrt ((m+1:ℕ):ℝ)):ℂ) (freePinPartialLp k V),(freePinPartial_memLp k V).coeFn_toLp] with z h1 h2
    rw [h1,Pi.smul_apply,smul_eq_mul]
    change freePinPartialLp k V z=freePinPartialSpectrum k V z at h2
    rw [h2,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  have hpoint:=actualPinSeparatedPointwise m δ hδ hδ1 k g hg
  have hpt:∀ᵐ z:FreeTupleTorus m ∂volume,ENNReal.ofReal (separatedParentScale δ z*‖v z‖^2)≤
      ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ))*
        (∫⁻ q:UnitTorus2,ENNReal.ofReal (pinParentWeight z q*‖pinProductSpectrum V (z,q)‖^2)):=by
    filter_upwards [hnorm,hpoint] with z h1 h2
    rw [h1,mul_left_comm,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc]
    exact mul_le_mul_left' h2 _
  apply le_trans (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (by finiteness),actualPinWeightedIntegral]
  have hU:complexExchangeEnergy (m+1) u≤complexExchangeEnergy (m+1) g:=actualPhysicalBallEnergyContraction _ (by omega) δ g hg
  have hUfin:complexExchangeEnergy (m+1) u≠⊤:=(lt_of_le_of_lt hU (lt_top_iff_ne_top.mpr hE)).ne
  exact mul_le_mul_left' ((actualTrueFreeWeightedBound _ (by omega) u hu hUfin).trans (mul_le_mul_left' hU _)) _

#print axioms actualPinSeparatedIntegral
end
end ASEPTwoPin
