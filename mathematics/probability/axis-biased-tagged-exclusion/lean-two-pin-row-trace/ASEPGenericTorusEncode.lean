import ASEPGenericTorusWeak
import ASEPGenericEndpointCharacteristicTransfer
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
def asepTorusEncode {I:Type*} (r:ℝ):C(I→ℝ,I→Circle):=
  ⟨fun x i=>Circle.exp (r*x i),continuous_pi fun i=>Circle.exp.continuous.comp (continuous_const.mul (continuous_apply i))⟩
def asepTorusDecode {I:Type*} (r:ℝ):C(I→Circle,I→ℝ):=
  ⟨fun z i=>r⁻¹*Real.arcsin ((z i:ℂ).im),continuous_pi fun i=>continuous_const.mul (Real.continuous_arcsin.comp (Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_apply i))))⟩
theorem asepTorusDecodeEncode {I:Type*} (r:ℝ) (hr:0<r) (x:I→ℝ) (hx:∀i,|r*x i|≤Real.pi/2):
    asepTorusDecode r (asepTorusEncode r x)=x:=by
  funext i
  change r⁻¹*Real.arcsin (((Circle.exp (r*x i)):ℂ).im)=x i
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.arcsin_sin (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2]
  field_simp
theorem asepTorusEncodeCharacter {I:Type*} [Fintype I] (r:ℝ)(k:I→ℤ)(x:I→ℝ):
    asepTorusCharacter k (asepTorusEncode r x)=asepCharacteristicPhase (∑i:I,(r*(k i:ℝ))*x i):=by
  change (∏i:I,((Circle.exp (r*x i):Circle):ℂ)^k i)=_
  simp_rw [Circle.coe_exp,←Complex.exp_int_mul,←Complex.exp_sum]
  unfold asepCharacteristicPhase
  congr 1
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring
#print axioms asepTorusDecodeEncode
#print axioms asepTorusEncodeCharacter
end
end ASEPTwoPin
