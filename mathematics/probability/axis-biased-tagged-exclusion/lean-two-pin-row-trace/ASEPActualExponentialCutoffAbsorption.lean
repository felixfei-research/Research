import ASEPActualCutoffDegreeWeighted
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualCutoffPowerAbsorption (p γ c x:ℝ) (hx:1≤x) (hc:0<c)
    (k:ℕ) (hk:p≤γ*(k:ℝ)):
    x^p*Real.exp (-c*x^γ)≤(k.factorial:ℝ)/c^k:=by
  have hxp:0<x:=by linarith
  have ht:0<c*x^γ:=mul_pos hc (Real.rpow_pos_of_pos hxp _)
  have he:=Real.pow_div_factorial_le_exp (c*x^γ) ht.le k
  have hfac:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have h:= (div_le_iff₀ hfac).mp he
  have hpow:x^p≤(x^γ)^k:=by
    rw [←Real.rpow_natCast (x^γ),←Real.rpow_mul hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hk
  have hh:=mul_le_mul_of_nonneg_left hpow (show 0≤c^k by positivity)
  rw [←mul_pow] at hh
  have h1:=hh.trans h
  have h2:0<c^k:=pow_pos hc _
  have h3:0<Real.exp (c*x^γ):=Real.exp_pos _
  rw [show -c*x^γ=-(c*x^γ) by ring,Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ h3 h2).2
  nlinarith

theorem actualCutoffPolynomialAbsorbed (p γ c:ℝ) (hγ:0<γ) (hc:0<c):
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ,((n:ℝ)+1)^p*Real.exp (-c*((n:ℝ)+1)^γ)≤ C / ((n:ℝ)+1)^2:=by
  obtain ⟨k,hk⟩:=exists_nat_ge ((p+2)/γ)
  have hkp:p+2≤γ*(k:ℝ):=by
    have h:= (div_le_iff₀ hγ).mp hk
    linarith
  refine ⟨(k.factorial:ℝ)/c^k,by positivity,?_⟩
  intro n
  let x:ℝ:=(n:ℝ)+1
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hxp:0<x:=by linarith
  have h:=actualCutoffPowerAbsorption (p+2) γ c x hx hc k hkp
  rw [Real.rpow_add hxp,Real.rpow_two] at h
  change x^p*Real.exp (-c*x^γ)≤_
  apply (le_div_iff₀ (sq_pos_of_pos hxp)).2
  nlinarith


theorem actualCutoffPolynomialSummable (p γ c:ℝ) (hγ:0<γ) (hc:0<c):
    Summable (fun n:ℕ=>((n:ℝ)+1)^p*Real.exp (-c*((n:ℝ)+1)^γ)):=by
  obtain ⟨C,hC,h⟩:=actualCutoffPolynomialAbsorbed p γ c hγ hc
  apply summable_of_sum_range_le (c:=2*C)
  · intro n;positivity
  · intro N
    have htel (n:ℕ):C/((n:ℝ)+1)^2≤2*C*(1/((n:ℝ)+1)-1/((n:ℝ)+2)):=by
      let x:ℝ:=(n:ℝ)+1
      have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
      have hx0:0<x:=by linarith
      rw [show (n:ℝ)+2=x+1 by unfold x;ring]
      change C/x^2≤2*C*(1/x-1/(x+1))
      have he:1/x-1/(x+1)=1/(x*(x+1)):=by field_simp;ring
      rw [he, mul_one_div]
      apply (div_le_div_iff₀ (sq_pos_of_pos hx0) (by positivity)).2
      nlinarith [mul_nonneg hC.le (mul_nonneg hx0.le (sub_nonneg.mpr hx))]
    calc
      _≤∑ n∈Finset.range N,2*C*(1/((n:ℝ)+1)-1/((n:ℝ)+2)):=Finset.sum_le_sum (fun n _=>(h n).trans (htel n))
      _=2*C*(1-1/((N:ℝ)+1)):=by
        rw [←Finset.mul_sum]
        have ht:=Finset.sum_range_sub' (fun n:ℕ=>1/((n:ℝ)+1)) N
        push_cast at ht
        norm_num [add_assoc] at ht
        simpa using congrArg (fun x:ℝ=>2*C*x) ht
      _≤2*C:=by
        nlinarith [mul_nonneg hC.le (show 0≤1/((N:ℝ)+1) by positivity)]

#print axioms actualCutoffPowerAbsorption
#print axioms actualCutoffPolynomialAbsorbed
#print axioms actualCutoffPolynomialSummable
end
end ASEPTwoPin
