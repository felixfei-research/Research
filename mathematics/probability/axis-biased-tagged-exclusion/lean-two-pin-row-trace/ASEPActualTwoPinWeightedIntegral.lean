import ASEPActualTwoPinWeightedPointwise
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : IsProbabilityMeasure twoPinHaar:=by unfold twoPinHaar;infer_instance

theorem actualTwoPinWeightedIntegral (m:ℕ) (v:FreeTupleL2 (m+2)):
    (∫⁻ z:FreeTupleTorus m,∫⁻ qr:TwoPinTorus,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum v (z,qr)‖^2) ∂twoPinHaar)=
      ∫⁻ w:FreeTupleTorus (m+2),ENNReal.ofReal (freeTupleSymbol w*‖v w‖^2/referenceFiberLog (m+2) (freeTotalMomentum w)):=by
  let f:=fun w:FreeTupleTorus (m+2)=>ENNReal.ofReal (freeTupleSymbol w*‖v w‖^2/referenceFiberLog (m+2) (freeTotalMomentum w))
  let e:=freeTwoPinTorusSplit m
  have hm:=MeasurePreserving.symm e (freeTwoPinTorusSplit_MP m)
  have hf:AEMeasurable (fun w:FreeTupleTorus m×TwoPinTorus=>f (e.symm w)) ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=by
    have hv:AEMeasurable f (volume:Measure (FreeTupleTorus (m+2))):=by
      unfold f
      apply AEMeasurable.ennreal_ofReal
      apply AEMeasurable.div
      · have hc:Continuous (fun z:FreeTupleTorus (m+2)=>freeTupleSymbol z):=by
          unfold freeTupleSymbol
          exact continuous_finset_sum _ (fun i _=>(((fourier 1:C(UnitAddCircle,ℂ)).continuous.comp (continuous_apply i)).sub continuous_const).norm.pow 2)
        exact hc.aemeasurable.mul ((Lp.memLp v).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const)
      · exact ((referenceFiberLog_measurable _).comp (freeTotalMomentum_continuous _).measurable).aemeasurable
    exact hv.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  rw [←hm.lintegral_comp_emb e.symm.measurableEmbedding f]
  change _=∫⁻ w:FreeTupleTorus m×TwoPinTorus,f (e.symm w) ∂((volume:Measure (FreeTupleTorus m)).prod twoPinHaar)
  rw [lintegral_prod _ hf]
  congr 1;funext z;congr 1;funext qr
  obtain ⟨q,r⟩:=qr
  unfold f twoPinProductSpectrum twoPinParentWeight e
  rw [freeTwoPinJoin_symbol,freeTwoPinJoin_total]
  congr 1;ring

theorem actualLowTwoPinTrace (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (a b:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    let u:=actualPhysicalBallProjection (m+2) (by omega) δ g hg
    let G:=actualFreeTupleSeq m (pinSlice a (pinSlice b u))
      (pinSlice_l2 (pinSlice b u) a (pinSlice_l2 u b (actualPhysicalBallL2 (m+2) (by omega) δ g hg)))
    (∑' k:FreeTupleIndex m→ℤ,ENNReal.ofReal (‖G k‖^2))≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
        ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g):=by
  intro u G
  let hu:=actualPhysicalBallL2 (m+2) (by omega) δ g hg
  let V:=freeTupleSpectrum (actualFreeTupleSeq (m+2) u hu)
  let k:=jointIndexEquiv.symm a
  let l:=jointIndexEquiv.symm b
  let v:=freeTupleSpectrum G
  rw [←freeSpectrumNormIntegral G]
  have hnorm:∀ᵐ z:FreeTupleTorus m ∂volume,‖v z‖^2=(((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ))*‖freeTwoPinPartialSpectrum k l V z‖^2:=by
    change ∀ᵐ z:FreeTupleTorus m ∂volume,‖freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a (pinSlice b u)) (pinSlice_l2 (pinSlice b u) a (pinSlice_l2 u b hu))) z‖^2=_
    rw [actualTwoFreePinSlice_spectrum m u hu a b]
    filter_upwards [Lp.coeFn_smul (↑(Real.sqrt (((m+1:ℕ):ℝ)*((m+2:ℕ):ℝ))):ℂ) (freeTwoPinPartialLp k l V),(freeTwoPinPartial_memLp k l V).coeFn_toLp] with z h1 h2
    rw [h1,Pi.smul_apply,smul_eq_mul]
    change freeTwoPinPartialLp k l V z=freeTwoPinPartialSpectrum k l V z at h2
    rw [h2,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  have hpoint:=actualTwoPinWeightedPointwise m δ hδ hδ1 k l g hg
  have hpt:∀ᵐ z:FreeTupleTorus m ∂volume,ENNReal.ofReal (‖v z‖^2)≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
        (∫⁻ qr:TwoPinTorus,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum V (z,qr)‖^2) ∂twoPinHaar):=by
    filter_upwards [hnorm,hpoint] with z h1 h2
    rw [h1,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,mul_assoc (((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞))]
    exact mul_le_mul_left' h2 _
  apply le_trans (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (by finiteness),actualTwoPinWeightedIntegral]
  have hU:complexExchangeEnergy (m+2) u≤complexExchangeEnergy (m+2) g:=actualPhysicalBallEnergyContraction _ (by omega) δ g hg
  have hUfin:complexExchangeEnergy (m+2) u≠⊤:=(lt_of_le_of_lt hU (lt_top_iff_ne_top.mpr hE)).ne
  exact mul_le_mul_left' ((actualTrueFreeWeightedBound _ (by omega) u hu hUfin).trans (mul_le_mul_left' hU _)) _

theorem actualLowTwoPinCloudTrace (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (a b:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+2) g≠⊤):
    let u:=actualPhysicalBallProjection (m+2) (by omega) δ g hg
    homogeneousSqMass m (pinSlice a (pinSlice b u))≤
      ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
        ((36000*((m+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+2) g):=by
  intro u
  rw [←freeTupleExtensionMass]
  exact actualLowTwoPinTrace m δ hδ hδ1 a b g hg hE

#print axioms actualLowTwoPinCloudTrace
#print axioms actualTwoPinWeightedIntegral
#print axioms actualLowTwoPinTrace
end
end ASEPTwoPin
