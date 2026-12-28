import ASEPActualTaggedShiftOrientations
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualTaggedLowerCoefficients (γ c:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (C:ℕ):
    ∃ M:ℝ≥0∞,M≠⊤ ∧ ∀ n:ℕ,∀ E:ℝ≥0∞,
      let δ:=actualVacancyCutoffDelta γ c n
      2*(2*(taggedLowBoundA n δ E+taggedLowBoundB n δ E)+taggedLowBoundC C n δ E)≤ M*E:=by
  obtain ⟨K,hK,h⟩:=actualVacancyCutoffUniformCoefficients γ c hγ hγ1 hc
  let A:=ENNReal.ofReal (386*K)
  let B:=ENNReal.ofReal (82944000*(3+c)^2*K)
  let D:=ENNReal.ofReal ((C:ℝ)*(2+96*K))
  refine ⟨2*(2*(A+B)+D),by unfold A B D;finiteness,?_⟩
  intro n E δ
  let x:ℝ:=(n:ℝ)+1
  have hn:0≤(n:ℝ):=by positivity
  have hx:1≤x:=by unfold x;linarith
  have hnx:(n:ℝ)≤x:=by unfold x;linarith
  have hd0:0<δ:=actualVacancyCutoffDelta_pos _ _ _
  have hd1:δ≤1:=actualVacancyCutoffDelta_le_one _ _ hc.le _
  have hN:=h n
  change x^4*δ≤K ∧ x^2*δ^2≤K ∧ x^3*δ≤K ∧
      x^2*δ^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2≤(3+c)^2*K at hN
  have hA:taggedLowBoundA n δ E≤A*E:=by
    have hpi:1≤Real.pi:=by linarith [Real.two_le_pi]
    have hd:δ/Real.pi≤δ:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [mul_le_mul_of_nonneg_left hpi hd0.le])
    have h1:2*(n:ℝ)*(δ/Real.pi)*(n:ℝ)*(1+192*(n:ℝ))≤386*K:=by
      calc
        _≤2*x*δ*x*(193*x):=by gcongr; unfold x;linarith
        _=386*(x^3*δ):=by ring
        _≤_:=mul_le_mul_of_nonneg_left hN.2.2.1 (by norm_num)
    unfold taggedLowBoundA A
    have he:ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi)*(n:ℝ)*(1+192*(n:ℝ)))=
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(n:ℝ≥0∞)*(1+192*(n:ℝ≥0∞)):=by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (by norm_num:0≤(1:ℝ)) (by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by norm_num:0≤(192:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    rw [←mul_assoc,←he]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal h1) E
  have hB:taggedLowBoundB n δ E≤B*E:=by
    have h2:144*δ^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2*((n+1:ℕ):ℝ)*16*36000*((n+1:ℕ):ℝ)≤82944000*(3+c)^2*K:=by
      have hh:=hN.2.2.2
      push_cast
      change 144*δ^2*(Real.log (2+x/δ))^2*x*16*36000*x≤_
      push_cast at hh
      change x^2*δ^2*(Real.log (2+x/δ))^2≤_ at hh
      nlinarith only [hh]
    unfold taggedLowBoundB B
    have he:ENNReal.ofReal (144*δ^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2*((n+1:ℕ):ℝ)*16*36000*((n+1:ℕ):ℝ))=
      ENNReal.ofReal (144*δ^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2)*((n+1:ℕ):ℝ≥0∞)*16*36000*((n+1:ℕ):ℝ≥0∞):=by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    have hh:=mul_le_mul_right' (ENNReal.ofReal_le_ofReal h2) E
    rw [he] at hh
    simpa only [mul_assoc] using hh
  have hC:taggedLowBoundC C n δ E≤D*E:=by
    have h3:(C:ℝ)*(2+96*(n:ℝ)^2*δ^2)≤(C:ℝ)*(2+96*K):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh: (n:ℝ)^2*δ^2≤x^2*δ^2:=by gcongr
      nlinarith [hh.trans hN.2.1]
    unfold taggedLowBoundC D
    have he:ENNReal.ofReal ((C:ℝ)*(2+96*(n:ℝ)^2*δ^2))=
      (C:ℝ≥0∞)*(2+96*(n:ℝ≥0∞)^2*ENNReal.ofReal (δ^2)):=by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_add (by norm_num:0≤(2:ℝ)) (by positivity),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(96:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow,ENNReal.ofReal_natCast]
      exact hn
    have hh:=mul_le_mul_right' (ENNReal.ofReal_le_ofReal h3) E
    rw [he] at hh
    simpa only [mul_assoc] using hh
  apply (mul_le_mul_left' (add_le_add (mul_le_mul_left' (add_le_add hA hB) 2) hC) 2).trans
  ring_nf
  exact le_rfl
#print axioms actualTaggedLowerCoefficients
end
end ASEPTwoPin
