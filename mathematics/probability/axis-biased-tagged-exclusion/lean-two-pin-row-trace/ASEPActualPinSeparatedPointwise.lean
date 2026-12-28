import ASEPActualFreeHighSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
set_option maxHeartbeats 1000000
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def separatedParentScale {m:ℕ} (δ:ℝ) (z:FreeTupleTorus m):ℝ:=
  if 2*δ≤physicalMomentumRadius (freeTotalMomentum z) then (physicalMomentumRadius (freeTotalMomentum z))^2 else 0
theorem separatedParentScale_nonneg {m:ℕ} (δ:ℝ) (z:FreeTupleTorus m):0≤separatedParentScale δ z:=by
  unfold separatedParentScale;split_ifs <;> positivity
theorem separatedParentScale_measurable (m:ℕ) (δ:ℝ):Measurable (separatedParentScale (m:=m) δ):=
  Measurable.ite (measurableSet_le measurable_const (physicalMomentumRadius_continuous.measurable.comp (freeTotalMomentum_continuous m).measurable))
    ((physicalMomentumRadius_continuous.measurable.comp (freeTotalMomentum_continuous m).measurable).pow_const 2) measurable_const

theorem actualSeparatedParentScalar (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (z:FreeTupleTorus m):
    ENNReal.ofReal (separatedParentScale δ z)*
      (∫⁻ q:UnitTorus2 in shiftedRadiusDisk (freeTotalMomentum z) δ,
        ENNReal.ofReal (referenceFiberLog (m+1) (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q)))≤
      ENNReal.ofReal (80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ)):=by
  let R:=physicalMomentumRadius (freeTotalMomentum z)
  by_cases h:2*δ≤R
  · have hR:0<R:=by linarith
    have hE:0≤freeTupleSymbol z:=by unfold freeTupleSymbol;positivity
    have hB:=actualSeparatedLogDiskIntegral (m+1) (freeTotalMomentum z) δ (freeTupleSymbol z) hδ hδ1 hE h
    apply le_trans (mul_le_mul_left' hB _)
    unfold separatedParentScale
    rw [if_pos h,←ENNReal.ofReal_mul (sq_nonneg _)]
    have he:R^2*(80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ)/R^2)=80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ):=by
      rw [←mul_div_assoc,mul_comm (R^2) _,mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
    change ENNReal.ofReal (R^2*(80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ)/R^2))≤_
    rw [he]
  · unfold separatedParentScale
    rw [if_neg h,ENNReal.ofReal_zero,zero_mul]
    exact zero_le _

theorem actualPinSeparatedPointwise (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (k:Fin 2→ℤ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+1) (actualPhysicalBallProjection (m+1) (by omega) δ g hg) (actualPhysicalBallL2 (m+1) (by omega) δ g hg))
    ∀ᵐ z:FreeTupleTorus m ∂volume,
      ENNReal.ofReal (separatedParentScale δ z*‖freePinPartialSpectrum k v z‖^2)≤
        ENNReal.ofReal (80*δ^2*Real.log (2+((m+1:ℕ):ℝ)/δ))*
        (∫⁻ q:UnitTorus2,ENNReal.ofReal (pinParentWeight z q*‖pinProductSpectrum v (z,q)‖^2)):=by
  intro v
  have hI:Integrable (freePinMode k v) ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=
    (freePinMode_memLp k v).integrable (by norm_num)
  filter_upwards [hI.prod_right_ae,actualPinProductLowSupport m δ g hg] with z hz hs
  let s:=shiftedRadiusDisk (freeTotalMomentum z) δ
  let a:=fun q:UnitTorus2=>freePinMode k v (z,q)
  let w:=pinParentWeight z
  by_cases h:0<freeTupleSymbol z
  · have hwpos (q:UnitTorus2):0<w q:=div_pos (add_pos_of_pos_of_nonneg h (scalarTorusSymbol_nonneg q)) (referenceFiberLog_pos _ _)
    have hcs:=pinWeightedCauchy s a w hz.restrict (pinParentWeight_measurable z).aemeasurable hwpos
    have he:freePinPartialSpectrum k v z=∫ q:UnitTorus2 in s,a q:=by
      unfold freePinPartialSpectrum
      rw [←integral_indicator (shiftedRadiusDisk_measurable _ _)]
      apply integral_congr_ae
      filter_upwards [hs] with q hq
      change a q=s.indicator a q
      by_cases hq':q∈s
      · rw [Set.indicator_of_mem hq']
      · rw [Set.indicator_of_notMem hq']
        unfold a freePinMode
        rw [hq hq',mul_zero]
    have hnorm (q:UnitTorus2):‖a q‖=‖pinProductSpectrum v (z,q)‖:=by unfold a freePinMode;rw [norm_mul,mFourier_point_norm,one_mul]
    have hinv (q:UnitTorus2):(w q)⁻¹=referenceFiberLog (m+1) (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q):=by
      unfold w pinParentWeight;rw [inv_div]
    simp_rw [hnorm,hinv] at hcs
    rw [←he] at hcs
    have hS:0≤separatedParentScale δ z:=separatedParentScale_nonneg δ z
    rw [ENNReal.ofReal_mul hS]
    have hscalar:=actualSeparatedParentScalar m δ hδ hδ1 z
    apply le_trans (mul_le_mul_left' hcs _)
    rw [mul_left_comm, mul_comm (∫⁻ q:UnitTorus2 in s,ENNReal.ofReal (w q*‖pinProductSpectrum v (z,q)‖^2))]
    exact mul_le_mul' hscalar (lintegral_mono' Measure.restrict_le_self le_rfl)
  · have h0:freeTupleSymbol z=0:=le_antisymm (le_of_not_gt h) (by unfold freeTupleSymbol;positivity)
    have hg:=actualParentFreeSymbolGap m (m+1) (by omega) (by omega) z
    rw [h0] at hg
    have hR:physicalMomentumRadius (freeTotalMomentum z)=0:=by
      have hpos:0<4*((m+1:ℕ):ℝ):=by positivity
      have hh:physicalMomentumRadius (freeTotalMomentum z)^2≤0:=(div_le_iff₀ hpos).mp hg |>.trans (by simp)
      nlinarith [sq_nonneg (physicalMomentumRadius (freeTotalMomentum z))]
    have hS0:separatedParentScale δ z=0:=by
      unfold separatedParentScale
      rw [if_neg (by rw [hR];linarith)]
    rw [hS0,zero_mul,ENNReal.ofReal_zero]
    exact zero_le _

#print axioms actualPinSeparatedPointwise
end
end ASEPTwoPin
