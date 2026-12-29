import ASEPActualPalmRPMixedCutoffLowBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmRPMixedGlobalUniform
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hC1:C≤1):
    ∃K:ℝ≥0∞,K≠⊤∧∀(R:ℝ) (n:ℕ) (hn:0<n)
      (g v:GlobalCloudL2) (hG:∀B,B.card≠n→g B=0) (hV:∀B,B.card≠n→v B=0),
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      let s:=actualDoubleLogCutoff χ1 χ2 γ 0 R n
      ENNReal.ofReal (‖actualRPFormL2 (fun B=>actualFixedCutoffLp n hn p hp hb g B-(s:ℂ)*g B) v‖^2)≤
      K*complexExchangeEnergy n g*complexExchangeEnergy n v:=by
  obtain ⟨M,hM,hpoly⟩:=actualCutoffPolynomialFourUniform γ c C hγ hc hC
  let K0:ℝ≥0∞:=4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*M)
  refine ⟨K0,by unfold K0;finiteness,?_⟩
  intro R n hn g v hG hV p hp hb s
  let r:=C*actualVacancyCutoffDelta γ c n
  have hr0:0≤r:=(mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)).le
  have hr1:r≤1:=by unfold r;exact (mul_le_mul_of_nonneg_left (actualVacancyCutoffDelta_le_one _ _ hc.le _) hC.le).trans (by simpa using hC1)
  have hrπ:r<Real.pi:=hr1.trans_lt (by linarith [Real.two_le_pi])
  have hpow:(n:ℝ)^3≤((n:ℝ)+1)^4:=by
    have hx:1≤(n:ℝ)+1:=by linarith [show 0≤(n:ℝ) by positivity]
    calc
      _≤((n:ℝ)+1)^3:=by gcongr;linarith
      _≤_:=pow_le_pow_right₀ hx (by decide)
  have hRr:(n:ℝ)^3*(r/Real.pi)≤M:=by
    have hratio:r/Real.pi≤r:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi,hr0])
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans ((mul_le_mul_of_nonneg_right hpow hr0).trans (hpoly n))
  have hcoef:ENNReal.ofReal (2*(r/Real.pi))*(n:ℝ≥0∞)^3≤ENNReal.ofReal (2*M):=by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have H:=actualRPMixedCutoffLowBound χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn r le_rfl hr0 hrπ g v (actualReferenceVecL2 g) (actualReferenceVecL2 v) hG hV
  apply H.trans
  calc
    _=4*(24+9*(4608:ℝ≥0∞)^2)*(ENNReal.ofReal (2*(r/Real.pi))*(n:ℝ≥0∞)^3)*complexExchangeEnergy n g*complexExchangeEnergy n v:=by ring
    _≤_:=mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hcoef _) _) _

#print axioms actualPalmRPMixedGlobalUniform
end
end ASEPTwoPin
