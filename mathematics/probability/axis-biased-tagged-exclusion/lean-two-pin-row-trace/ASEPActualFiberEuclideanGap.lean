import ASEPActualFiberPhysicalSymbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualAxisSymbolLower (x:ℝ) (hx:|x|≤Real.pi):
    4/Real.pi^2*x^2≤2*(1-Real.cos x):=by
  have hh:|x/2|≤Real.pi/2:=by rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))];exact div_le_div_of_nonneg_right hx (by norm_num)
  have h:=Real.mul_abs_le_abs_sin hh
  have hs:(2/Real.pi*|x/2|)^2≤|Real.sin (x/2)|^2:=
    (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr h
  rw [sq_abs,mul_pow,show |x/2|^2=x^2/4 by rw [sq_abs];ring] at hs
  have hc:=Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hc
  have he:2*(1-Real.cos x)=4*Real.sin (x/2)^2:=by
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  rw [he]
  calc
    4/Real.pi^2*x^2=4*((2/Real.pi)^2*(x^2/4)):=by ring
    _≤4*Real.sin (x/2)^2:=mul_le_mul_of_nonneg_left hs (by norm_num)

theorem actualPhysicalFiberEuclideanGap (n:ℕ) (hn:0<n) (K:ℝ×ℝ) (u:JointDegreeRep n→ℂ)
    (hK0:|K.1|≤Real.pi) (hK1:|K.2|≤Real.pi):
    ENNReal.ofReal (4/Real.pi^2*(K.1^2+K.2^2))*
      (∑' A:JointDegreeRep n,ENNReal.ofReal (‖u A‖^2))≤
      2*(n:ℝ≥0∞)*actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u):=by
  apply le_trans _ (actualPhysicalFiberSymbolGap n hn K u)
  have hh:=add_le_add (actualAxisSymbolLower K.1 hK0) (actualAxisSymbolLower K.2 hK1)
  rw [←mul_add] at hh
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hh) _

#print axioms actualAxisSymbolLower
#print axioms actualPhysicalFiberEuclideanGap
end
end ASEPTwoPin
