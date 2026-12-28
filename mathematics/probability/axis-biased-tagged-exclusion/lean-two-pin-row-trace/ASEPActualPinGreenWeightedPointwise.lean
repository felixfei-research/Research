import ASEPActualFinitePathPinDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def parentGreenScale {m:ℕ} (z:FreeTupleTorus m):ℝ:=
  if 0<freeTupleSymbol z then ((Real.log (2+((m+1:ℕ):ℝ)/freeTupleSymbol z))^2)⁻¹ else 0
theorem parentGreenScale_nonneg {m:ℕ} (z:FreeTupleTorus m):0≤parentGreenScale z:=by
  unfold parentGreenScale;split_ifs <;> positivity

theorem parentGreenScale_scalar {m:ℕ} (z:FreeTupleTorus m):
    ENNReal.ofReal (parentGreenScale z)*
      (∫⁻ q:UnitTorus2,ENNReal.ofReal (referenceFiberLog (m+1) (freeTotalMomentum z+q)/(freeTupleSymbol z+scalarTorusSymbol q)))≤16:=by
  by_cases h:0<freeTupleSymbol z
  · have hG:=actualShiftedLogGreen (m+1) (by omega) (freeTupleSymbol z) h (freeTotalMomentum z)
    apply le_trans (mul_le_mul_left' hG _)
    unfold parentGreenScale
    rw [if_pos h,←ENNReal.ofReal_mul (by positivity)]
    have hL:0<Real.log (2+((m+1:ℕ):ℝ)/freeTupleSymbol z):=by
      apply Real.log_pos
      have hh:0≤((m+1:ℕ):ℝ)/freeTupleSymbol z:=by positivity
      linarith
    have he:((Real.log (2+((m+1:ℕ):ℝ)/freeTupleSymbol z))^2)⁻¹*(16*(Real.log (2+((m+1:ℕ):ℝ)/freeTupleSymbol z))^2)=16:=by rw [mul_left_comm,inv_mul_cancel₀ (pow_ne_zero 2 hL.ne'),mul_one]
    rw [he]
    norm_num
  · unfold parentGreenScale
    rw [if_neg h,ENNReal.ofReal_zero,zero_mul];norm_num

theorem actualPinGreenWeightedPointwise (m:ℕ) (k:Fin 2→ℤ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    let v:=freeTupleSpectrum (actualFreeTupleSeq (m+1) g hg)
    ∀ᵐ z:FreeTupleTorus m ∂volume,
      ENNReal.ofReal (parentGreenScale z*‖freePinPartialSpectrum k v z‖^2)≤
        16*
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
    have hS:0≤parentGreenScale z:=parentGreenScale_nonneg z
    rw [ENNReal.ofReal_mul hS]
    have hscalar:=parentGreenScale_scalar z
    apply le_trans (mul_le_mul_left' hcs _)
    rw [mul_left_comm, mul_comm (∫⁻ q:UnitTorus2 in s,ENNReal.ofReal (w q*‖pinProductSpectrum v (z,q)‖^2))]
    unfold s
    rw [Measure.restrict_univ]
    exact mul_le_mul' hscalar le_rfl
  · have hS0:parentGreenScale z=0:=by unfold parentGreenScale;rw [if_neg h]
    rw [hS0,zero_mul,ENNReal.ofReal_zero]
    exact zero_le _

#print axioms actualPinGreenWeightedPointwise
end
end ASEPTwoPin
