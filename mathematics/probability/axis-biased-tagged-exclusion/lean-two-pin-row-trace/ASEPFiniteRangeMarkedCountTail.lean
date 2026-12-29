import ASEPFiniteRangeMarkedCountMoment
import ASEPFiniteRangeMarkedInfiniteMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedArrowSumScaleReal (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (d:ℝ) (F:ASEPFiniteRangeMarkedObservable D) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowSum D p S (fun z=>(d:ℂ)*F z) u).re=d*(asepFiniteRangeMarkedArrowSum D p S F u).re:=by
  have h:asepFiniteRangeMarkedArrowSum D p S (fun z=>(d:ℂ)*F z)=(d:ℂ) • asepFiniteRangeMarkedArrowSum D p S F:=by
    change asepFiniteRangeMarkedArrowSum D p S ((d:ℂ) • F) = _
    simp only [←asepFiniteRangeMarkedUnnormalizedArrowLinearApply,map_smul]
  rw [h,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]

theorem asepFiniteRangeMarkedIterateCountDomination (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (d:ℝ) (hd:0≤d) (hF:∀u,(F u).re≤d*(asepFiniteRangeMarkedCountExp D u).re)
    (k:ℕ) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowIterate D p S F k u).re≤
      ((asepFiniteRangeFiniteArrowRate D p S+∑i∈D,p i)^k*d)*(asepFiniteRangeMarkedCountExp D u).re:=by
  let A:=asepFiniteRangeFiniteArrowRate D p S+∑i∈D,p i
  have hA:0≤A:=add_nonneg (asepFiniteRangeFiniteArrowRateNonneg D p hp S) (Finset.sum_nonneg fun i _=>hp i)
  induction k generalizing u with
  | zero=>simpa [asepFiniteRangeMarkedArrowIterate] using hF u
  | succ k ih=>
    rw [asepFiniteRangeMarkedArrowIterate]
    change _≤(A^(k+1)*d)*(asepFiniteRangeMarkedCountExp D u).re
    have he:∀z,(asepFiniteRangeMarkedArrowIterate D p S F k z).re≤(((A^k*d:ℝ):ℂ)*asepFiniteRangeMarkedCountExp D z).re:=by
      intro z;rw [Complex.re_ofReal_mul];exact ih z
    calc
      _≤(asepFiniteRangeMarkedArrowSum D p S (fun z=>((A^k*d:ℝ):ℂ)*asepFiniteRangeMarkedCountExp D z) u).re:=
        asepFiniteRangeMarkedArrowSumReMono D p hp S _ _ he u
      _≤(A^k*d)*(A*(asepFiniteRangeMarkedCountExp D u).re):=by
        rw [asepFiniteRangeMarkedArrowSumScaleReal]
        exact mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedCountExpGenerator D p hp S u) (mul_nonneg (pow_nonneg hA _) hd)
      _=_:=by rw [pow_succ];ring

theorem asepFiniteRangeMarkedPoissonCountDomination (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀u,‖F u‖≤M) (d:ℝ) (hd:0≤d)
    (hF:∀u,(F u).re≤d*(asepFiniteRangeMarkedCountExp D u).re) (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowPoisson D p S F t u).re≤
      Real.exp ((∑i∈D,p i)*t)*d*(asepFiniteRangeMarkedCountExp D u).re:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  let A:=R+∑i∈D,p i
  let B:=d*(asepFiniteRangeMarkedCountExp D u).re
  have hA:0≤A:=add_nonneg (asepFiniteRangeFiniteArrowRateNonneg D p hp S) (Finset.sum_nonneg fun i _=>hp i)
  have h1:Summable (fun k:ℕ=>(((t^k/(k.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F k u):=
    asepFiniteRangeMarkedArrowPoissonSummable D p hp S F M hM t ht u
  have h2:Summable (fun k:ℕ=>((A*t)^k/(k.factorial:ℝ))*B):=(Real.summable_pow_div_factorial (A*t)).mul_right B
  unfold asepFiniteRangeMarkedArrowPoisson
  rw [Complex.re_ofReal_mul,Complex.re_tsum h1]
  have hh:(∑'k:ℕ,((((t^k/(k.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F k u).re)≤
      ∑'k:ℕ,((A*t)^k/(k.factorial:ℝ))*B:=by
    apply Summable.tsum_le_tsum _ (Complex.reCLM.summable h1) h2
    · intro k
      change ((((t^k/(k.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F k u).re≤_
      rw [Complex.re_ofReal_mul]
      calc
        _≤(t^k/(k.factorial:ℝ))*((A^k*d)*(asepFiniteRangeMarkedCountExp D u).re):=
          mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedIterateCountDomination D p hp S F d hd hF k u) (by positivity)
        _=_:=by unfold B;rw [mul_pow];ring
  have he:(∑'k:ℕ,((A*t)^k/(k.factorial:ℝ))*B)=Real.exp (A*t)*B:=by
    rw [tsum_mul_right,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [he] at hh
  calc
    _≤Real.exp (-(R*t))*(Real.exp (A*t)*B):=mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _=_:=by
      rw [←mul_assoc,←Real.exp_add]
      have hE:-(R*t)+A*t=(∑i∈D,p i)*t:=by unfold A;ring
      rw [hE]
      unfold B
      ring

#print axioms asepFiniteRangeMarkedArrowSumScaleReal
#print axioms asepFiniteRangeMarkedIterateCountDomination
#print axioms asepFiniteRangeMarkedPoissonCountDomination
end
end ASEPTwoPin
