import ASEPGenericMartingaleComplexPastMultiplier
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepCharacteristicPhaseSubOne (x:ℝ):‖asepCharacteristicPhase x-1‖≤2*|x|:=by
  by_cases hx:|x|≤1
  · unfold asepCharacteristicPhase
    have hz:‖(x:ℂ)*Complex.I‖≤1:=by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] using hx
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] using Complex.norm_exp_sub_one_le hz
  · calc
      _≤‖asepCharacteristicPhase x‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _=2:=by rw [asepCharacteristicPhaseNorm];norm_num
      _≤_:=by linarith [lt_of_not_ge hx]

def asepCompensatedCharacteristicStep (x d:ℝ):ℂ:=asepCharacteristicPhase x*Complex.exp (d:ℂ)-1

theorem asepCompensatedCharacteristicTaylor (x d:ℝ) (hd:0≤d) (hd1:d≤1):
    ‖asepCompensatedCharacteristicStep x d-((x:ℂ)*Complex.I+(d:ℂ)-(x:ℂ)^2/2)‖≤
      4*|x|^3+4*d*|x|+d^2:=by
  have hdn:‖(d:ℂ)‖≤1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using hd1
  have h1:‖Complex.exp (d:ℂ)-1‖≤2*d:=by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using Complex.norm_exp_sub_one_le hdn
  have h2:‖Complex.exp (d:ℂ)-1-(d:ℂ)‖≤d^2:=by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] using Complex.norm_exp_sub_one_sub_id_le hdn
  have h3:=asepCharacteristicTaylorGlobal x
  have h4:=asepCharacteristicPhaseSubOne x
  let A:=asepCharacteristicPhase x-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)
  let B:=(asepCharacteristicPhase x-1)*(Complex.exp (d:ℂ)-1)
  let E:=Complex.exp (d:ℂ)-1-(d:ℂ)
  have H:asepCompensatedCharacteristicStep x d-((x:ℂ)*Complex.I+(d:ℂ)-(x:ℂ)^2/2)=A+B+E:=by
    unfold asepCompensatedCharacteristicStep A B E
    ring
  rw [H]
  calc
    _≤‖A‖+‖B‖+‖E‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _≤4*|x|^3+(2*|x|)*(2*d)+d^2:=by
      apply add_le_add _ h2
      apply add_le_add h3
      unfold B
      rw [norm_mul]
      exact mul_le_mul h4 h1 (norm_nonneg _) (by positivity)
    _=_:=by ring

#print axioms asepCharacteristicPhaseSubOne
#print axioms asepCompensatedCharacteristicTaylor
end
end ASEPTwoPin
