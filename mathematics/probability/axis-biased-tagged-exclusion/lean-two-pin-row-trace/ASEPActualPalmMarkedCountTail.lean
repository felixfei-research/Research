import ASEPActualPalmMarkedCountMoment
import ASEPActualPalmMarkedInfiniteMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedArrowSumScaleReal (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (d:ℝ) (F:ActualPalmMarkedObservable) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowSum p S (fun z=>(d:ℂ)*F z) u).re=d*(actualPalmMarkedArrowSum p S F u).re:=by
  have h:actualPalmMarkedArrowSum p S (fun z=>(d:ℂ)*F z)=(d:ℂ) • actualPalmMarkedArrowSum p S F:=by
    change actualPalmMarkedArrowSum p S ((d:ℂ) • F) = _
    simp only [←actualPalmMarkedUnnormalizedArrowLinearApply,map_smul]
  rw [h,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]

theorem actualPalmMarkedIterateCountDomination (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedObservable) (d:ℝ) (hd:0≤d) (hF:∀u,(F u).re≤d*(actualPalmMarkedCountExp u).re)
    (k:ℕ) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowIterate p S F k u).re≤
      ((actualPalmFiniteArrowRate p S+∑i:Fin 4,p i)^k*d)*(actualPalmMarkedCountExp u).re:=by
  let A:=actualPalmFiniteArrowRate p S+∑i:Fin 4,p i
  have hA:0≤A:=add_nonneg (actualPalmFiniteArrowRateNonneg p hp S) (Finset.sum_nonneg fun i _=>hp i)
  induction k generalizing u with
  | zero=>simpa [actualPalmMarkedArrowIterate] using hF u
  | succ k ih=>
    rw [actualPalmMarkedArrowIterate]
    change _≤(A^(k+1)*d)*(actualPalmMarkedCountExp u).re
    have he:∀z,(actualPalmMarkedArrowIterate p S F k z).re≤(((A^k*d:ℝ):ℂ)*actualPalmMarkedCountExp z).re:=by
      intro z;rw [Complex.re_ofReal_mul];exact ih z
    calc
      _≤(actualPalmMarkedArrowSum p S (fun z=>((A^k*d:ℝ):ℂ)*actualPalmMarkedCountExp z) u).re:=
        actualPalmMarkedArrowSumReMono p hp S _ _ he u
      _≤(A^k*d)*(A*(actualPalmMarkedCountExp u).re):=by
        rw [actualPalmMarkedArrowSumScaleReal]
        exact mul_le_mul_of_nonneg_left (actualPalmMarkedCountExpGenerator p hp S u) (mul_nonneg (pow_nonneg hA _) hd)
      _=_:=by rw [pow_succ];ring

theorem actualPalmMarkedPoissonCountDomination (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmMarkedObservable) (M:ℝ) (hM:∀u,‖F u‖≤M) (d:ℝ) (hd:0≤d)
    (hF:∀u,(F u).re≤d*(actualPalmMarkedCountExp u).re) (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowPoisson p S F t u).re≤
      Real.exp ((∑i:Fin 4,p i)*t)*d*(actualPalmMarkedCountExp u).re:=by
  let R:=actualPalmFiniteArrowRate p S
  let A:=R+∑i:Fin 4,p i
  let B:=d*(actualPalmMarkedCountExp u).re
  have hA:0≤A:=add_nonneg (actualPalmFiniteArrowRateNonneg p hp S) (Finset.sum_nonneg fun i _=>hp i)
  have h1:Summable (fun k:ℕ=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F k u):=
    actualPalmMarkedArrowPoissonSummable p hp S F M hM t ht u
  have h2:Summable (fun k:ℕ=>((A*t)^k/(k.factorial:ℝ))*B):=(Real.summable_pow_div_factorial (A*t)).mul_right B
  unfold actualPalmMarkedArrowPoisson
  rw [Complex.re_ofReal_mul,Complex.re_tsum h1]
  have hh:(∑'k:ℕ,((((t^k/(k.factorial:ℝ)):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F k u).re)≤
      ∑'k:ℕ,((A*t)^k/(k.factorial:ℝ))*B:=by
    apply Summable.tsum_le_tsum _ (Complex.reCLM.summable h1) h2
    · intro k
      change ((((t^k/(k.factorial:ℝ)):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F k u).re≤_
      rw [Complex.re_ofReal_mul]
      calc
        _≤(t^k/(k.factorial:ℝ))*((A^k*d)*(actualPalmMarkedCountExp u).re):=
          mul_le_mul_of_nonneg_left (actualPalmMarkedIterateCountDomination p hp S F d hd hF k u) (by positivity)
        _=_:=by unfold B;rw [mul_pow];ring
  have he:(∑'k:ℕ,((A*t)^k/(k.factorial:ℝ))*B)=Real.exp (A*t)*B:=by
    rw [tsum_mul_right,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [he] at hh
  calc
    _≤Real.exp (-(R*t))*(Real.exp (A*t)*B):=mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _=_:=by
      rw [←mul_assoc,←Real.exp_add]
      have hE:-(R*t)+A*t=(∑ i:Fin 4,p i)*t:=by unfold A;ring
      rw [hE]
      unfold B
      ring

#print axioms actualPalmMarkedArrowSumScaleReal
#print axioms actualPalmMarkedIterateCountDomination
#print axioms actualPalmMarkedPoissonCountDomination
end
end ASEPTwoPin
