import ASEPActualHalfShiftUnrestricted
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPinHalfShiftUnrestrictedPointwise (m:ℕ) (j:Fin 2) (k:Fin 2→ℤ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+1) g hg)
    ∀ᵐ z:FreeTupleTorus m ∂volume,
      ENNReal.ofReal (parentHalfShift j z*‖freePinPartialSpectrum k v z‖^2)≤
        ENNReal.ofReal (33280*(Real.log (2+((m+1:ℕ):ℝ)))^2)*
        (∫⁻ q:UnitTorus2,ENNReal.ofReal (pinParentWeight z q*‖pinProductSpectrum v (z,q)‖^2)):=by
  intro v
  have hI:Integrable (freePinMode k v) ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=
    (freePinMode_memLp k v).integrable (by norm_num)
  filter_upwards [hI.prod_right_ae] with z hz
  let s:Set UnitTorus2:=Set.univ
  let a:=fun q:UnitTorus2=>freePinMode k v (z,q)
  let w:=pinParentWeight z
  by_cases h:0<freeTupleSymbol z
  · have hwpos (q:UnitTorus2):0<w q:=div_pos (add_pos_of_pos_of_nonneg h (scalarTorusSymbol_nonneg q)) (referenceFiberLog_pos _ _)
    have hcs:=pinWeightedCauchy s a w hz.restrict (pinParentWeight_measurable z).aemeasurable hwpos
    have he:freePinPartialSpectrum k v z=∫ q:UnitTorus2 in s,a q:=by unfold freePinPartialSpectrum s a;rw [Measure.restrict_univ]
    have hnorm (q:UnitTorus2):‖a q‖=‖pinProductSpectrum v (z,q)‖:=by unfold a freePinMode;rw [norm_mul,mFourier_point_norm,one_mul]
    have hinv (q:UnitTorus2):(w q)⁻¹=referenceFiberLog (m+1) (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q):=by
      unfold w pinParentWeight;rw [inv_div]
    simp_rw [hnorm,hinv] at hcs
    rw [←he] at hcs
    have hS:0≤parentHalfShift j z:=abs_nonneg _
    rw [ENNReal.ofReal_mul hS]
    have hscalar:=actualUnrestrictedHalfShiftScalar m (m+1) (by omega) (by omega) z j
    apply le_trans (mul_le_mul_left' hcs _)
    rw [mul_left_comm, mul_comm (∫⁻ q:UnitTorus2 in s,ENNReal.ofReal (w q*‖pinProductSpectrum v (z,q)‖^2))]
    unfold s
    rw [Measure.restrict_univ]
    exact mul_le_mul' hscalar le_rfl
  · have h0:freeTupleSymbol z=0:=le_antisymm (le_of_not_gt h) (by unfold freeTupleSymbol;positivity)
    have hg:=actualParentFreeSymbolGap m (m+1) (by omega) (by omega) z
    rw [h0] at hg
    have hR:physicalMomentumRadius (freeTotalMomentum z)=0:=by
      have hpos:0<4*((m+1:ℕ):ℝ):=by positivity
      have hh:physicalMomentumRadius (freeTotalMomentum z)^2≤0:=(div_le_iff₀ hpos).mp hg |>.trans (by simp)
      nlinarith [sq_nonneg (physicalMomentumRadius (freeTotalMomentum z))]
    have hS:=actualHalfShift_axis_le (freeTotalMomentum z) j
    rw [hR,zero_div] at hS
    have hS0:parentHalfShift j z=0:=le_antisymm hS (abs_nonneg _)
    rw [hS0,zero_mul,ENNReal.ofReal_zero]
    exact zero_le _

#print axioms actualPinHalfShiftUnrestrictedPointwise
end
end ASEPTwoPin
