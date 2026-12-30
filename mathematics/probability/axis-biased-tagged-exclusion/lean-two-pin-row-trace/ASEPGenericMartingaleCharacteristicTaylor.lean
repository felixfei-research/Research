import ASEPFiniteRangeGeneratingSupportUnconditionalModelFCLTCovarianceData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepCharacteristicPhase (x:ℝ):ℂ:=Complex.exp ((x:ℂ)*Complex.I)

theorem asepCharacteristicPhaseNorm (x:ℝ):‖asepCharacteristicPhase x‖=1:=
  Complex.norm_exp_ofReal_mul_I x

theorem asepCharacteristicPhaseAdd (x y:ℝ):
    asepCharacteristicPhase (x+y)=asepCharacteristicPhase x*asepCharacteristicPhase y:=by
  unfold asepCharacteristicPhase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

theorem asepCharacteristicTaylorSmall (x:ℝ) (hx:|x|≤1):
    ‖asepCharacteristicPhase x-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)‖≤|x|^3:=by
  have hz:‖(x:ℂ)*Complex.I‖≤1:=by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] using hx
  have H:=Complex.exp_bound hz (n:=3) (by decide)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ] at H
  norm_num [Complex.I_sq, mul_pow,div_eq_mul_inv, norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] at H
  have he:1+(x:ℂ)*Complex.I-(x:ℂ)^2/2=1+(x:ℂ)*Complex.I+-((x:ℂ)^2*((1:ℂ)/2)):=by ring
  unfold asepCharacteristicPhase
  rw [he]
  exact H.trans (by nlinarith only [pow_nonneg (abs_nonneg x) 3])

theorem asepCharacteristicTaylorGlobal (x:ℝ):
    ‖asepCharacteristicPhase x-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)‖≤4*|x|^3:=by
  by_cases hx:|x|≤1
  · exact (asepCharacteristicTaylorSmall x hx).trans (by nlinarith [pow_nonneg (abs_nonneg x) 3])
  have h:1≤|x|:=le_of_lt (lt_of_not_ge hx)
  calc
    _≤‖asepCharacteristicPhase x‖+‖1+(x:ℂ)*Complex.I-(x:ℂ)^2/2‖:=norm_sub_le _ _
    _≤1+(‖(1:ℂ)‖+‖(x:ℂ)*Complex.I‖+‖(x:ℂ)^2/2‖):=by
      rw [asepCharacteristicPhaseNorm]
      exact add_le_add_left ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _
    _=2+|x|+|x|^2/2:=by simp [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I];ring
    _≤4*|x|^3:=by
      have h2:=mul_le_mul_of_nonneg_right h (abs_nonneg x)
      have h3:=mul_le_mul_of_nonneg_right h (sq_nonneg |x|)
      nlinarith only [h,h2,h3]

#print axioms asepCharacteristicPhaseAdd
#print axioms asepCharacteristicTaylorSmall
#print axioms asepCharacteristicTaylorGlobal
end
end ASEPTwoPin
