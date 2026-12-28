import ASEPActualRPCutoffFixedDegreeStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualRPCutoffUniform (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃ K:ℝ≥0∞,K≠⊤∧∀ (R:ℝ) (n:ℕ)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (_hcard:∀B,B.card≠n→g B=0),
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      ENNReal.ofReal (|(actualRPFormL2 (actualDegreeBoundedCutoff n p hp hb g hg) g).re|^2)≤
      K*(complexExchangeEnergy n g)^2:=by
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  obtain ⟨N',hN'⟩:=hrtail
  obtain ⟨M,hM,hpoly⟩:=actualVacancyCutoffUniformCoefficients γ (c/2) hγ hγ1 (by positivity)
  let T:=max N N'
  let K0:ℝ≥0∞:=24+9*(4608:ℝ≥0∞)^2
  let K:=K0*((T:ℝ≥0∞)^2+ENNReal.ofReal (8*M))
  refine ⟨K,by unfold K K0;finiteness,?_⟩
  intro R n g hg hcard p hp hb
  by_cases hn:0<n
  · let F:=actualDegreeBoundedCutoff n p hp hb g hg
    let hF:=actualDegreeBoundedCutoffL2 n p hp hb g hg
    by_cases ht:n<T
    · have hFc:∀B,B.card≠n→F B=0:=by
        intro B hB;unfold F actualDegreeBoundedCutoff;rw [dif_pos hn]
        exact actualPhysicalBoundedMultiplier_homogeneous n hn p hp hb g hg B hB
      apply (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_re_le_norm _))).trans
      change ENNReal.ofReal (‖actualRPFormL2 F g‖^2)≤_
      apply (actualUnrestrictedRPBothL2 n hn F g hF hg hFc hcard).trans
      apply (mul_le_mul_left' (actualDegreeBoundedCutoffEnergy n p hp hb g hg) _).trans
      have hN2:(n:ℝ≥0∞)^2≤(T:ℝ≥0∞)^2:=by
        have he:(n:ℝ≥0∞)≤T:=by exact_mod_cast ht.le
        exact pow_le_pow_left' he _
      have hK:K0*(n:ℝ≥0∞)^2≤K:=mul_le_mul_left' (hN2.trans le_self_add) _
      calc
        _=K0*(n:ℝ≥0∞)^2*(complexExchangeEnergy n g)^2:=by unfold K0;ring
        _≤_:=mul_le_mul_right' hK _
    · have htail:T≤n:=le_of_not_gt ht
      have hrad:r n≤actualVacancyCutoffDelta γ (c/2) n:=(hN' n ((le_max_right _ _).trans htail)).trans (hN n ((le_max_left _ _).trans htail))
      have hπ:r n<Real.pi:=(hrad.trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)).trans_lt (by linarith [Real.two_le_pi])
      have hB:=actualRPCutoffLowBound χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn (r n) (hr n) (hr0 n) hπ g hg hcard
      simp only [actualDegreeBoundedCutoff,hn,dif_pos]
      apply hB.trans
      have hpoly':((n:ℝ)+1)^3*actualVacancyCutoffDelta γ (c/2) n≤M:=(hpoly n).2.2.1
      have hpow:(n:ℝ)^3≤((n:ℝ)+1)^3:=by nlinarith [sq_nonneg (n:ℝ),show 0≤(n:ℝ) by positivity]
      have hratio:r n/Real.pi≤r n:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi,hr0 n])
      have hRr:(n:ℝ)^3*(r n/Real.pi)≤M:=by
        calc
          _≤(n:ℝ)^3*r n:=mul_le_mul_of_nonneg_left hratio (by positivity)
          _≤((n:ℝ)+1)^3*actualVacancyCutoffDelta γ (c/2) n:=mul_le_mul hpow hrad (hr0 n) (by positivity)
          _≤M:=hpoly'
      have hE1:ENNReal.ofReal (2*(r n/Real.pi))*(n:ℝ≥0∞)^3≤ENNReal.ofReal (2*M):=by
        rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by exact mul_nonneg (by norm_num) (div_nonneg (hr0 n) Real.pi_pos.le))]
        apply ENNReal.ofReal_le_ofReal
        nlinarith
      have hK:4*K0*ENNReal.ofReal (2*M)≤K:=by
        have he:4*K0*ENNReal.ofReal (2*M)=K0*ENNReal.ofReal (8*M):=by
          rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
          ring
        rw [he]
        exact mul_le_mul_left' le_add_self _
      calc
        _=4*K0*(ENNReal.ofReal (2*(r n/Real.pi))*(n:ℝ≥0∞)^3)*(complexExchangeEnergy n g)^2:=by unfold K0;ring
        _≤(4*K0*ENNReal.ofReal (2*M))*(complexExchangeEnergy n g)^2:=mul_le_mul_right' (mul_le_mul_left' hE1 _) _
        _≤_:=mul_le_mul_right' hK _
  · simp [actualDegreeBoundedCutoff,hn,actualRPForm_diagonal_re_zero]

#print axioms actualRPCutoffUniform
end
end ASEPTwoPin
