import ASEPActualTwoFreePinSlice
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : IsProbabilityMeasure twoPinHaar:=by unfold twoPinHaar;infer_instance

def twoPinParentWeight {m:ℕ} (z:FreeTupleTorus m) (qr:TwoPinTorus):ℝ:=
  (freeTupleSymbol z+scalarTorusSymbol qr.1+scalarTorusSymbol qr.2)/
    referenceFiberLog (m+2) (freeTotalMomentum z+qr.1+qr.2)
theorem twoPinParentWeight_measurable {m:ℕ} (z:FreeTupleTorus m):Measurable (twoPinParentWeight z):=by
  unfold twoPinParentWeight
  exact ((measurable_const.add (scalarTorusSymbol_continuous.measurable.comp measurable_fst)).add
    (scalarTorusSymbol_continuous.measurable.comp measurable_snd)).div
    ((referenceFiberLog_measurable _).comp ((measurable_const.add measurable_fst).add measurable_snd))

def twoPinParentPositiveWeight {m:ℕ} (z:FreeTupleTorus m) (qr:TwoPinTorus):ℝ:=
  if 0<scalarTorusSymbol qr.1 then twoPinParentWeight z qr else 1
theorem twoPinParentPositiveWeight_pos {m:ℕ} (z:FreeTupleTorus m) (qr:TwoPinTorus):
    0<twoPinParentPositiveWeight z qr:=by
  unfold twoPinParentPositiveWeight
  split_ifs with h
  · unfold twoPinParentWeight
    exact div_pos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by unfold freeTupleSymbol;positivity) h)
      (scalarTorusSymbol_nonneg _)) (referenceFiberLog_pos _ _)
  · norm_num
theorem twoPinParentPositiveWeight_measurable {m:ℕ} (z:FreeTupleTorus m):Measurable (twoPinParentPositiveWeight z):=
  Measurable.ite (measurableSet_lt measurable_const (scalarTorusSymbol_continuous.measurable.comp measurable_fst)) (twoPinParentWeight_measurable z) measurable_const

theorem twoPinHaar_ae_positive:∀ᵐ qr:TwoPinTorus ∂twoPinHaar,0<scalarTorusSymbol qr.1:=by
  exact Measure.quasiMeasurePreserving_fst.ae scalarTorusSymbol_ae_pos

theorem actualTwoPinWeightedPointwise (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (k l:Fin 2→ℤ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+2) (actualPhysicalBallProjection (m+2) (by omega) δ g hg) (actualPhysicalBallL2 (m+2) (by omega) δ g hg))
    ∀ᵐ z:FreeTupleTorus m ∂volume,ENNReal.ofReal (‖freeTwoPinPartialSpectrum k l v z‖^2)≤
      ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*
      (∫⁻ qr:TwoPinTorus,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum v (z,qr)‖^2) ∂twoPinHaar):=by
  intro v
  have hI:Integrable (freeTwoPinMode k l v) ((volume:Measure (FreeTupleTorus m)).prod twoPinHaar):=
    (freeTwoPinMode_memLp k l v).integrable (by norm_num)
  filter_upwards [hI.prod_right_ae,actualTwoPinProductLowSupport m δ g hg] with z hz hs
  let s:={qr:TwoPinTorus|physicalMomentumRadius (freeTotalMomentum z+qr.1+qr.2)≤δ}
  let a:=fun qr:TwoPinTorus=> freeTwoPinMode k l v (z,qr)
  let w:=twoPinParentPositiveWeight z
  have hsm:MeasurableSet s:=measurableSet_le (physicalMomentumRadius_continuous.measurable.comp ((measurable_const.add measurable_fst).add measurable_snd)) measurable_const
  have hcs:=twoPinWeightedCauchy twoPinHaar s a w hz.restrict (twoPinParentPositiveWeight_measurable z).aemeasurable (twoPinParentPositiveWeight_pos z)
  have he:freeTwoPinPartialSpectrum k l v z=∫ qr:TwoPinTorus in s,a qr ∂twoPinHaar:=by
    unfold freeTwoPinPartialSpectrum
    rw [←integral_indicator hsm]
    apply integral_congr_ae
    filter_upwards [hs] with qr hp
    change a qr=s.indicator a qr
    by_cases hq:qr∈s
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]
      unfold a freeTwoPinMode
      rw [hp (lt_of_not_ge hq),mul_zero]
  have h1:(∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal (w qr*‖a qr‖^2) ∂twoPinHaar)=
      ∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal (twoPinParentWeight z qr*‖twoPinProductSpectrum v (z,qr)‖^2) ∂twoPinHaar:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae twoPinHaar_ae_positive (s:=s)] with qr hq
    unfold w twoPinParentPositiveWeight a freeTwoPinMode
    rw [if_pos hq,norm_mul,norm_mul,mFourier_point_norm,mFourier_point_norm,one_mul,one_mul]
  have h2:(∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal ((w qr)⁻¹) ∂twoPinHaar)≤
      ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ)):=by
    have heq:(∫⁻ qr:TwoPinTorus in s,ENNReal.ofReal ((w qr)⁻¹) ∂twoPinHaar)=
      ∫⁻ qr:TwoPinTorus,twoPinScalarKernel (m+2) (freeTotalMomentum z) (freeTupleSymbol z) δ qr.1 qr.2 ∂twoPinHaar:=by
      rw [←lintegral_indicator hsm]
      apply lintegral_congr_ae
      filter_upwards [twoPinHaar_ae_positive] with qr hq
      by_cases h:qr∈s
      · rw [Set.indicator_of_mem h]
        unfold w twoPinParentPositiveWeight twoPinParentWeight twoPinScalarKernel
        change physicalMomentumRadius (freeTotalMomentum z+qr.1+qr.2)≤δ at h
        rw [if_pos hq,inv_div,if_pos h]
      · rw [Set.indicator_of_notMem h]
        unfold twoPinScalarKernel
        change ¬physicalMomentumRadius (freeTotalMomentum z+qr.1+qr.2)≤δ at h
        rw [if_neg h]
    rw [heq]
    unfold twoPinHaar
    change (∫⁻ qr:TwoPinTorus,Function.uncurry (twoPinScalarKernel (m+2) (freeTotalMomentum z) (freeTupleSymbol z) δ) qr ∂((volume:Measure UnitTorus2).prod volume))≤_
    rw [lintegral_prod _ (twoPinKernel_measurable _ _ _ _).aemeasurable]
    exact actualTwoPinLowScalarKernel _ _ _ δ (by unfold freeTupleSymbol;positivity) hδ hδ1
  rw [←he,h1] at hcs
  apply hcs.trans
  rw [mul_comm]
  exact mul_le_mul' h2 (lintegral_mono' Measure.restrict_le_self le_rfl)

#print axioms actualTwoPinWeightedPointwise
end
end ASEPTwoPin
