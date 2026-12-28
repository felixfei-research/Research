import ASEPActualPinHalfShiftPointwise
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPinWeightedIntegral (m:ℕ) (v:FreeTupleL2 (m+1)):
    (∫⁻ z:FreeTupleTorus m,∫⁻ q:UnitTorus2,ENNReal.ofReal (pinParentWeight z q*‖pinProductSpectrum v (z,q)‖^2))=
      ∫⁻ w:FreeTupleTorus (m+1),ENNReal.ofReal (freeTupleSymbol w*‖v w‖^2/referenceFiberLog (m+1) (freeTotalMomentum w)):=by
  let f:=fun w:FreeTupleTorus (m+1)=>ENNReal.ofReal (freeTupleSymbol w*‖v w‖^2/referenceFiberLog (m+1) (freeTotalMomentum w))
  let e:=freePinTorusSplit m
  have hm:=MeasurePreserving.symm e (freePinTorusSplit_MP m)
  have hf:AEMeasurable (fun w:FreeTupleTorus m×UnitTorus2=>f (e.symm w)) ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=by
    have hv: AEMeasurable f (volume:Measure (FreeTupleTorus (m+1))):=by
      unfold f
      apply AEMeasurable.ennreal_ofReal
      apply AEMeasurable.div
      · have hc:Continuous (fun z:FreeTupleTorus (m+1)=>freeTupleSymbol z):=by
          unfold freeTupleSymbol
          exact continuous_finset_sum _ (fun i _=>(((fourier 1:C(UnitAddCircle,ℂ)).continuous.comp (continuous_apply i)).sub continuous_const).norm.pow 2)
        exact hc.aemeasurable.mul ((Lp.memLp v).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const)
      · unfold referenceFiberLog
        change AEMeasurable (fun w:FreeTupleTorus (m+1)=>Real.log (2+((m+1:ℕ):ℝ)/physicalMomentumRadius (freeTotalMomentum w))) volume
        exact ((measurable_const.add (measurable_const.div (physicalMomentumRadius_continuous.measurable.comp (freeTotalMomentum_continuous _).measurable))).log).aemeasurable
    exact hv.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  rw [←hm.lintegral_comp_emb e.symm.measurableEmbedding f,lintegral_prod _ hf]
  congr 1;funext z;congr 1;funext q
  unfold f pinProductSpectrum pinParentWeight e
  rw [freePinTorusSplit_symm,freePinJoin_symbol,freePinJoin_total]
  congr 1;ring

theorem actualPinHalfShiftIntegral (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (j:Fin 2) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (m+1) g≠⊤):
    let u:=actualPhysicalBallProjection (m+1) (by omega) δ g hg
    let v:=freeTupleSpectrum (actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a (actualPhysicalBallL2 (m+1) (by omega) δ g hg)))
    (∫⁻ z:FreeTupleTorus m,ENNReal.ofReal (parentHalfShift j z*‖v z‖^2))≤
      (m+1:ℕ)*(ENNReal.ofReal (8320*δ*(Real.log (2+((m+1:ℕ):ℝ)/δ^2))^2))*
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
  have hpoint:=actualPinHalfShiftPointwise m δ hδ hδ1 j k g hg
  have hpt:∀ᵐ z:FreeTupleTorus m ∂volume,ENNReal.ofReal (parentHalfShift j z*‖v z‖^2)≤
      ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (8320*δ*(Real.log (2+((m+1:ℕ):ℝ)/δ^2))^2)*
        (∫⁻ q:UnitTorus2,ENNReal.ofReal (pinParentWeight z q*‖pinProductSpectrum V (z,q)‖^2)):=by
    filter_upwards [hnorm,hpoint] with z h1 h2
    rw [h1,mul_left_comm,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc]
    exact mul_le_mul_left' h2 _
  apply le_trans (lintegral_mono_ae hpt)
  rw [lintegral_const_mul' _ _ (by finiteness),actualPinWeightedIntegral]
  have hU:complexExchangeEnergy (m+1) u≤complexExchangeEnergy (m+1) g:=actualPhysicalBallEnergyContraction _ (by omega) δ g hg
  have hUfin:complexExchangeEnergy (m+1) u≠⊤:=(lt_of_le_of_lt hU (lt_top_iff_ne_top.mpr hE)).ne
  exact mul_le_mul_left' ((actualTrueFreeWeightedBound _ (by omega) u hu hUfin).trans (mul_le_mul_left' hU _)) _

#print axioms actualPinWeightedIntegral
#print axioms actualPinHalfShiftIntegral
end
end ASEPTwoPin
