import ASEPActualConveyorCommutatorLowBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualConveyorCommutatorUniform (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃ K:ℝ≥0∞,K≠⊤∧∀ (R:ℝ) (rev:Bool) (n:ℕ)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (_hcard:∀B,B.card≠n→g B=0),
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      let D:=actualOrientedConveyorDifference rev
      let V:=D g
      let hV:=actualOrientedConveyorDifference_l2 rev g hg
      homogeneousSqMass n (fun B=>D (actualDegreeBoundedCutoff n p hp hb g hg) B-actualDegreeBoundedCutoff n p hp hb V hV B)≤
      K*complexExchangeEnergy n g:=by
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  obtain ⟨N',hN'⟩:=hrtail
  obtain ⟨M,hM,hpoly⟩:=actualVacancyCutoffUniformCoefficients γ (c/2) hγ hγ1 (by positivity)
  let T:=max N N'
  let K:ℝ≥0∞:=4*(T:ℝ≥0∞)+ENNReal.ofReal (32*M)
  refine ⟨K,by unfold K;finiteness,?_⟩
  intro R rev n g hg hcard p hp hb D V hV
  by_cases ht:n<T
  · apply (homogeneousSqMass_sub n _ _).trans
    have h1:homogeneousSqMass n (D (actualDegreeBoundedCutoff n p hp hb g hg))≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=
      (actualOrientedConveyorDifferenceMass rev n _).trans (mul_le_mul_left' (actualDegreeBoundedCutoffEnergy n p hp hb g hg) _)
    have h2:homogeneousSqMass n (actualDegreeBoundedCutoff n p hp hb V hV)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=
      (actualDegreeBoundedCutoffMass n p hp hb V hV).trans (actualOrientedConveyorDifferenceMass rev n g)
    apply (mul_le_mul_left' (add_le_add h1 h2) 2).trans
    have he:2*((n:ℝ≥0∞)*complexExchangeEnergy n g+(n:ℝ≥0∞)*complexExchangeEnergy n g)=4*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by ring
    rw [he]
    apply mul_le_mul_right'
    exact (mul_le_mul_left' (by exact_mod_cast ht.le: (n:ℝ≥0∞)≤T) 4).trans (le_self_add)
  · by_cases hn:0<n
    · have htail:T≤n:=le_of_not_gt ht
      have hrad:r n≤actualVacancyCutoffDelta γ (c/2) n:=(hN' n ((le_max_right _ _).trans htail)).trans (hN n ((le_max_left _ _).trans htail))
      have hπ:r n<Real.pi:=(hrad.trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)).trans_lt (by linarith [Real.two_le_pi])
      have hB:=actualConveyorCommutatorLowBound χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC n hn (r n) (hr n) (hr0 n) hπ rev g hg hcard
      simp only [actualDegreeBoundedCutoff,hn,dif_pos] 
      apply hB.trans
      have hpoly':((n:ℝ)+1)^4*actualVacancyCutoffDelta γ (c/2) n≤M:=(hpoly n).1
      have hn1:0≤(n:ℝ):=by positivity
      have hpow:(n:ℝ)^2≤((n:ℝ)+1)^4:=by nlinarith [pow_nonneg (show 0≤(n:ℝ) by positivity) 4,pow_nonneg (show 0≤(n:ℝ) by positivity) 3]
      have hn2:(n:ℝ)≤((n:ℝ)+1)^4:=by nlinarith [pow_nonneg (show 0≤(n:ℝ) by positivity) 4,pow_nonneg (show 0≤(n:ℝ) by positivity) 3,sq_nonneg (n:ℝ)]
      have hA:(n:ℝ)* (r n/Real.pi)≤M:=by
        have hratio:r n/Real.pi≤r n:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi,hr0 n])
        calc
          _≤(n:ℝ)*r n:=mul_le_mul_of_nonneg_left hratio hn1
          _≤((n:ℝ)+1)^4*actualVacancyCutoffDelta γ (c/2) n:=mul_le_mul hn2 hrad (hr0 n) (by positivity)
          _≤M:=hpoly'
      have hB':(n:ℝ)^2*(r n/Real.pi)≤M:=by
        have hratio:r n/Real.pi≤r n:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi,hr0 n])
        calc
          _≤(n:ℝ)^2*r n:=mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
          _≤((n:ℝ)+1)^4*actualVacancyCutoffDelta γ (c/2) n:=mul_le_mul hpow hrad (hr0 n) (by positivity)
          _≤M:=hpoly'
      have hE1:(n:ℝ≥0∞)*ENNReal.ofReal (2*(r n/Real.pi))≤ENNReal.ofReal (2*M):=by
        rw [←ENNReal.ofReal_natCast]
        rw [←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith
      have hE2:ENNReal.ofReal (2*(n:ℝ)*(r n/Real.pi))*(n:ℝ≥0∞)≤ENNReal.ofReal (2*M):=by
        rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by exact mul_nonneg (by positivity) (div_nonneg (hr0 n) Real.pi_pos.le))]
        apply ENNReal.ofReal_le_ofReal
        nlinarith
      apply (mul_le_mul_left' (add_le_add (mul_le_mul_right' hE1 _) (mul_le_mul_right' hE2 _)) 8).trans
      have he:8*(ENNReal.ofReal (2*M)*complexExchangeEnergy n g+ENNReal.ofReal (2*M)*complexExchangeEnergy n g)=
        ENNReal.ofReal (32*M)*complexExchangeEnergy n g:=by
        rw [ENNReal.ofReal_mul (by norm_num:0≤(32:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
        ring
      rw [he]
      exact mul_le_mul_right' (le_add_self) _
    · have hz:n=0:=by omega
      subst n
      simp [actualDegreeBoundedCutoff,V]
      -- Degree zero identity makes the commutator vanish.
      unfold homogeneousSqMass
      simp

#print axioms actualConveyorCommutatorUniform
end
end ASEPTwoPin
