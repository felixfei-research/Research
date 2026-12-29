import ASEPActualPalmOrdinaryLowShiftMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1200000

theorem actualOrdinaryVerticalLowShiftSummable (rev:Bool) (γ c C ρ:ℝ)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hU:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a
      (fun k=>actualTaggedDifference (if rev then .verticalReverse else .verticalForward) (u k)) n))≠⊤)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hr1:∀n,r n≤1) (hrtail:∀n,r n≤C*actualVacancyCutoffDelta γ c n):
    let p:Fin 2→ℤ:=if rev then Pi.single 1 1 else -(Pi.single 1 1)
    (∑'k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1))
      (actualDiagonalCloudDifference p (u (k+1))) (actualDiagonalCloudDifference_l2 p _ (hu (k+1))))≠⊤:=by
  intro p
  let j:=if rev then TaggedShiftKind.verticalReverse else TaggedShiftKind.verticalForward
  let G:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (r (k+1))
    (actualTaggedDifference j (u (k+1))) (actualTaggedDifference_l2 j _ (hu (k+1)))
  have hG:(∑'k,G k)≠⊤:=actualVacancyGeneralLowSummability γ c C ρ hγ hγ1 hc hC hρ j a u hu hU hE hW r hr ⟨0,fun n _=>hrtail n⟩
  obtain ⟨K,hK,hpoly⟩:=actualCutoffPolynomialFourUniform γ c C hγ hc hC
  let E:=fun n=>complexExchangeEnergy n (u n)
  have hE':(∑'k:ℕ,E (k+1))≠⊤:=ne_top_of_le_ne_top hE (ENNReal.tsum_comp_le_tsum_of_injective (f:=fun k:ℕ=>k+1) (by intro a b h;exact Nat.add_right_cancel h) E)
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
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left]
  finiteness

#print axioms actualOrdinaryVerticalLowShiftSummable
end
end ASEPTwoPin
