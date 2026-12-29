import ASEPActualPalmPhysicalMarkAxisNorm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualOrdinaryVerticalLowShiftQuantitative (rev:Bool) (γ c C ρ:ℝ)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hr1:∀n,r n≤1) (hrtail:∀n,r n≤C*actualVacancyCutoffDelta γ c n):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hU:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤),
    let p:Fin 2→ℤ:=if rev then Pi.single 1 1 else -(Pi.single 1 1)
    let j:=if rev then TaggedShiftKind.verticalReverse else TaggedShiftKind.verticalForward
    (∑'k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1))
      (actualDiagonalCloudDifference p (u (k+1))) (actualDiagonalCloudDifference_l2 p _ (hu (k+1))))≤
      K*((∑'n,complexExchangeEnergy n (u n))+(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2))):=by
  let j:=if rev then TaggedShiftKind.verticalReverse else TaggedShiftKind.verticalForward
  obtain ⟨K0,hK0,hKb⟩:=actualVacancyGeneralLowQuantitative γ c C ρ hγ hγ1 hc hC hρ j a r hr ⟨0,fun n _=>hrtail n⟩
  obtain ⟨K,hK,hpoly⟩:=actualCutoffPolynomialFourUniform γ c C hγ hc hC
  refine ⟨2*(K0+ENNReal.ofReal (2*K)),by finiteness,?_⟩
  intro u hu hU hE p j'
  let G:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (r (k+1))
    (actualTaggedDifference j (u (k+1))) (actualTaggedDifference_l2 j _ (hu (k+1)))
  have hG:=hKb u hu hU hE
  rw [actualGlobalLowTaggedMass] at hG
  let E:=fun n=>complexExchangeEnergy n (u n)
  have hcoef (n:ℕ):ENNReal.ofReal (2*(n:ℝ)*(r n/Real.pi))*(n:ℝ≥0∞)≤ENNReal.ofReal (2*K):=by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by have := hr n; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hx:1≤(n:ℝ)+1:=by linarith [show 0≤(n:ℝ) by positivity]
    have hy:(n:ℝ)^2≤((n:ℝ)+1)^4:=by
      calc
        _≤((n:ℝ)+1)^2:=by gcongr;linarith
        _≤_:=pow_le_pow_right₀ hx (by decide)
    have hp:(n:ℝ)^2*r n≤K:=
      (mul_le_mul hy (hrtail n) (hr n) (by positivity)).trans (hpoly n)
    have hdiv:r n/Real.pi≤r n:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [hr n,Real.two_le_pi,mul_nonneg (hr n) (show 0≤Real.pi-1 by linarith [Real.two_le_pi])])
    calc
      _≤2*(n:ℝ)*r n*(n:ℝ):=by gcongr
      _=2*((n:ℝ)^2*r n):=by ring
      _≤2*K:=by linarith
  have hb (k:ℕ):actualDegreeLowMass (k+1) (by omega) (r (k+1))
      (actualDiagonalCloudDifference p (u (k+1))) (actualDiagonalCloudDifference_l2 p _ (hu (k+1)))≤
      2*(G k+ENNReal.ofReal (2*K)*E (k+1)):=by
    have H:=actualOrdinaryVerticalLowShiftMass rev (k+1) (by omega) (r (k+1)) (hr _) (lt_of_le_of_lt (hr1 _) (by linarith [Real.two_le_pi])) (u (k+1)) (hu (k+1))
    apply H.trans
    exact mul_le_mul_left' (add_le_add_left (mul_le_mul_right' (hcoef (k+1)) _) _) _
  apply (ENNReal.tsum_le_tsum hb).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  have hEs:(∑'k:ℕ,E (k+1))≤∑'n,E n:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective E
  let W:=∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j' u) B‖^2)
  change (∑'k,G k)≤K0*((∑'n,E n)+W) at hG
  change 2*((∑'k,G k)+ENNReal.ofReal (2*K)*(∑'k:ℕ,E (k+1)))≤2*(K0+ENNReal.ofReal (2*K))*((∑'n,E n)+W)
  have hEs':(∑'k:ℕ,E (k+1))≤(∑'n,E n)+W:=hEs.trans le_self_add
  exact (mul_le_mul_left' (add_le_add hG (mul_le_mul_left' hEs' _)) 2).trans_eq (by ring)

#print axioms actualOrdinaryVerticalLowShiftQuantitative
end
end ASEPTwoPin
