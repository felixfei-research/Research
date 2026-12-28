import ASEPActualCommonPinBallisticBound
import ASEPActualExponentialCutoffAbsorption
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def ballisticDegreeRadius (c γ:ℝ) (n:ℕ):ℝ:=Real.exp (-c*((n:ℝ)+1)^γ)

theorem ballisticDegreeRadius_pos (c γ:ℝ) (n:ℕ):0<ballisticDegreeRadius c γ n:=Real.exp_pos _

theorem ballisticHighLogDegree (c γ:ℝ) (hc:0<c) (hγ:γ≤1) (n:ℕ):
    Real.log (2+((n+1:ℕ):ℝ)/ballisticDegreeRadius c γ n)≤(2+c)*((n:ℝ)+1):=by
  let x:ℝ:=(n:ℝ)+1
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hcg:0≤c*x^γ:=mul_nonneg hc.le (Real.rpow_nonneg hx0.le _)
  have hex:1≤Real.exp (c*x^γ):=by rw [←Real.exp_zero];gcongr
  have hp:x^γ≤x:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hγ
  have hlog:Real.log (2+x)≤2*x:=by
    linarith [Real.log_le_sub_one_of_pos (show 0<2+x by positivity)]
  unfold ballisticDegreeRadius
  push_cast
  change Real.log (2+x/Real.exp (-c*x^γ))≤_
  rw [show -c*x^γ=-(c*x^γ) by ring,Real.exp_neg,div_inv_eq_mul]
  have hb:2+x*Real.exp (c*x^γ)≤(2+x)*Real.exp (c*x^γ):=by nlinarith
  apply (Real.log_le_log (by positivity) hb).trans
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp]
  nlinarith [mul_le_mul_of_nonneg_left hp hc.le]

theorem ballisticLowCoefficientSummable (β c γ q s T:ℝ)
    (hβ:0<β) (hc:0<c) (hγ:0<γ) (hs:0≤s) (hT:0≤T):
    Summable (fun n:ℕ=> ((n:ℝ)+1)^q*Real.sqrt (T*((n:ℝ)+1))*s^β*
      (ballisticDegreeRadius c γ n)^(β/2)*lowDriftLogConstant β (n+1)):=by
  let C:ℝ:=Real.sqrt T*s^β*(8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)*4
  have hC:0≤C:=by unfold C;positivity
  have hsum:=actualCutoffPolynomialSummable (q+1/2+2) γ (c*(β/2)) hγ (by positivity)
  apply Summable.of_nonneg_of_le (f:=fun n:ℕ=>C*(((n:ℝ)+1)^(q+1/2+2)*Real.exp (-(c*(β/2))*((n:ℝ)+1)^γ)))
  · intro n;unfold lowDriftLogConstant ballisticDegreeRadius;positivity
  · intro n
    let x:ℝ:=(n:ℝ)+1
    have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
    have hx0:0<x:=by linarith
    have hl:0≤Real.log (2+x):=Real.log_nonneg (by linarith)
    have hl1:Real.log (2+x)≤2*x:=by
      linarith [Real.log_le_sub_one_of_pos (show 0<2+x by positivity)]
    have hslog:(Real.log (2+x))^2≤4*x^2:=by nlinarith [sq_le_sq₀ hl (by positivity:0≤2*x) |>.2 hl1]
    unfold ballisticDegreeRadius lowDriftLogConstant
    push_cast
    change x^q*Real.sqrt (T*x)*s^β*(Real.exp (-c*x^γ))^(β/2)*((8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)*(Real.log (2+x))^2)≤_
    rw [Real.sqrt_mul hT,show Real.sqrt x=x^(1/2:ℝ) from Real.sqrt_eq_rpow x,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    have he:(-c*x^γ)*(β/2)=-(c*(β/2))*x^γ:=by ring
    rw [he]
    have hfac:0≤x^q*Real.sqrt T*x^(1/2:ℝ)*s^β*Real.exp (-(c*(β/2))*x^γ)*((8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)):=by positivity
    calc
      _=(x^q*Real.sqrt T*x^(1/2:ℝ)*s^β*Real.exp (-(c*(β/2))*x^γ)*((8:ℝ)^(β/2)*(2+8*((β/4)⁻¹)^2)))*(Real.log (2+x))^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hslog hfac
      _=C*(x^(q+1/2+2)*Real.exp (-(c*(β/2))*x^γ)):=by
        unfold C
        rw [Real.rpow_add hx0,Real.rpow_add hx0,Real.rpow_two]
        ring
  · exact hsum.mul_left C

#print axioms ballisticHighLogDegree
#print axioms ballisticLowCoefficientSummable
end
end ASEPTwoPin
