import ASEPActualPalmCommonPinTailWeights
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCommonPinRadiusTail (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃N:ℕ,∀m:ℕ,N≤m→
      let s:=C*actualVacancyCutoffDelta γ c (m+2)
      0<s∧s≤1/4∧C*actualVacancyCutoffDelta γ c (m+1)≤√s:=by
  obtain ⟨N1,hN1⟩:=actualVacancyPrefactorTail γ c (4*C) hγ hc (by positivity)
  obtain ⟨N2,hN2⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  refine ⟨max N1 N2,?_⟩
  intro m hm s
  have hm1:N1≤m:=le_trans (le_max_left _ _) hm
  have hm2:N2≤m:=le_trans (le_max_right _ _) hm
  have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hs1:s≤1/4:=by
    have ht:=hN1 (m+2) (by omega)
    have hle:=actualVacancyCutoffDelta_le_one γ (c/2) (by positivity) (m+2)
    unfold s
    nlinarith
  refine ⟨hs0,hs1,?_⟩
  apply (sq_le_sq₀ (mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)).le (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt hs0.le]
  let x:ℝ:=(m:ℝ)+2
  have hx:1≤x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hr:x+1≤(3/2)*x:=by unfold x;linarith [show 0≤(m:ℝ) by positivity]
  have hp:(x+1)^γ≤(3/2)*x^γ:=by
    calc
      _≤((3/2)*x)^γ:=Real.rpow_le_rpow (by positivity) hr hγ.le
      _=(3/2:ℝ)^γ*x^γ:=by rw [Real.mul_rpow (by norm_num) hx0.le]
      _≤_:=by
        gcongr
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(3/2:ℝ)) hγ1
  have ht0:=hN2 (m+1) (by omega)
  unfold actualVacancyCutoffDelta at ht0
  have hex:((m+1:ℕ):ℝ)+1=x:=by unfold x;push_cast;ring
  rw [hex] at ht0
  have ht:C*Real.exp (-(c/2)*x^γ)≤1:=by
    have hpos:=Real.exp_pos (-(c/2)*x^γ)
    apply (mul_le_mul_right hpos).1
    rw [one_mul,mul_assoc,←Real.exp_add]
    convert ht0 using 2 <;> ring
  unfold s actualVacancyCutoffDelta
  rw [hex]
  have hex2:((m+2:ℕ):ℝ)+1=x+1:=by unfold x;push_cast;ring
  rw [hex2]
  change (C*Real.exp (-c*x^γ))^2≤C*Real.exp (-c*(x+1)^γ)
  rw [mul_pow,←Real.exp_nat_mul]
  have he:((2:ℕ):ℝ)*(-c*x^γ)=-(c/2)*x^γ+(-c*(3/2*x^γ)):=by norm_num;ring
  rw [he,Real.exp_add]
  calc
    _=C*(C*Real.exp (-(c/2)*x^γ))*Real.exp (-c*(3/2*x^γ)):=by ring
    _≤C*1*Real.exp (-c*(3/2*x^γ)):=by gcongr
    _≤_:=by rw [mul_one];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr hc.le))) hC.le

theorem actualCommonPinSqrtRadiusBound (γ c C:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C) (n:ℕ):
    √(C*actualVacancyCutoffDelta γ c (n+1))≤√C*ballisticDegreeRadius (c/2) γ n:=by
  rw [Real.sqrt_mul hC.le]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold actualVacancyCutoffDelta ballisticDegreeRadius
  rw [Real.sqrt_eq_rpow,←Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have hx:((n:ℝ)+1)^γ≤((↑(n+1:ℕ):ℝ)+1)^γ:=by
    apply Real.rpow_le_rpow (by positivity) _ hγ.le
    push_cast;linarith
  nlinarith [mul_le_mul_of_nonneg_left hx hc.le]

#print axioms actualCommonPinRadiusTail
#print axioms actualCommonPinSqrtRadiusBound
end
end ASEPTwoPin
