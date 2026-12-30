import ASEPFiniteRangeMarkedCountTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepFiniteRangeMarkedIncrementExp (D:Finset Site) (c:ℕ) (u:ASEPFiniteRangeMarkedState D):ℂ:=
  ((2:ℝ)^(asepFiniteRangeMarkedTotalCount D u-c):ℝ)

theorem asepFiniteRangeMarkedIncrementExpBulk (D:Finset Site) (c:ℕ) (i x:Site) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedIncrementExp D c (asepFiniteRangeMarkedArrowUpdate D (i,some x) u)=asepFiniteRangeMarkedIncrementExp D c u:=by
  unfold asepFiniteRangeMarkedIncrementExp
  rw [asepFiniteRangeMarkedTotalCountUpdate]
  simp

theorem asepFiniteRangeMarkedIncrementExpTag (D:Finset Site) (c:ℕ) (i:Site) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedIncrementExp D c (asepFiniteRangeMarkedArrowUpdate D (i,none) u)).re≤2*(asepFiniteRangeMarkedIncrementExp D c u).re:=by
  unfold asepFiniteRangeMarkedIncrementExp
  rw [asepFiniteRangeMarkedTotalCountUpdate]
  change (2:ℝ)^(asepFiniteRangeMarkedTotalCount D u+_ -c)≤2*(2:ℝ)^(asepFiniteRangeMarkedTotalCount D u-c)
  have H:asepFiniteRangeMarkedTotalCount D u+(if ((i,none):ASEPFiniteRangeArrowMark).2=none∧((i,none):ASEPFiniteRangeArrowMark).1∈D∧asepFiniteRangeArrowGate (i,none) u.1=true then 1 else 0)-c≤
     asepFiniteRangeMarkedTotalCount D u-c+1:=by split_ifs <;> omega
  have h:=pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) H
  rw [pow_succ] at h
  simpa [mul_comm] using h

theorem asepFiniteRangeMarkedIncrementExpGenerator (D:Finset Site) (c:ℕ) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowSum D p S (asepFiniteRangeMarkedIncrementExp D c) u).re≤
      (asepFiniteRangeFiniteArrowRate D p S+∑i∈D,p i)*(asepFiniteRangeMarkedIncrementExp D c u).re:=by
  unfold asepFiniteRangeMarkedArrowSum asepFiniteRangeFiniteArrowRate
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Complex.add_re]
  rw [←Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have H:=asepFiniteRangeMarkedIncrementExpTag D c i u
  simp_rw [asepFiniteRangeMarkedIncrementExpBulk]
  rw [Finset.sum_const,nsmul_eq_mul]
  push_cast
  have he:(p i*((S i).card+1)+p i)*(asepFiniteRangeMarkedIncrementExp D c u).re =
      p i*((S i).card*(asepFiniteRangeMarkedIncrementExp D c u).re+2*(asepFiniteRangeMarkedIncrementExp D c u).re):=by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_left H _) (hp i)

theorem asepFiniteRangeMarkedIterateIncrementDomination (D:Finset Site) (c:ℕ) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (d:ℝ) (hd:0≤d) (hF:∀u,(F u).re≤d*(asepFiniteRangeMarkedIncrementExp D c u).re)
    (k:ℕ) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowIterate D p S F k u).re≤
      ((asepFiniteRangeFiniteArrowRate D p S+∑i∈D,p i)^k*d)*(asepFiniteRangeMarkedIncrementExp D c u).re:=by
  let A:=asepFiniteRangeFiniteArrowRate D p S+∑i∈D,p i
  have hA:0≤A:=add_nonneg (asepFiniteRangeFiniteArrowRateNonneg D p hp S) (Finset.sum_nonneg fun i _=>hp i)
  induction k generalizing u with
  | zero=>simpa [asepFiniteRangeMarkedArrowIterate] using hF u
  | succ k ih=>
    rw [asepFiniteRangeMarkedArrowIterate]
    change _≤(A^(k+1)*d)*(asepFiniteRangeMarkedIncrementExp D c u).re
    have he:∀z,(asepFiniteRangeMarkedArrowIterate D p S F k z).re≤(((A^k*d:ℝ):ℂ)*asepFiniteRangeMarkedIncrementExp D c z).re:=by
      intro z;rw [Complex.re_ofReal_mul];exact ih z
    calc
      _≤(asepFiniteRangeMarkedArrowSum D p S (fun z=>((A^k*d:ℝ):ℂ)*asepFiniteRangeMarkedIncrementExp D c z) u).re:=
        asepFiniteRangeMarkedArrowSumReMono D p hp S _ _ he u
      _≤(A^k*d)*(A*(asepFiniteRangeMarkedIncrementExp D c u).re):=by
        rw [asepFiniteRangeMarkedArrowSumScaleReal]
        exact mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedIncrementExpGenerator D c p hp S u) (mul_nonneg (pow_nonneg hA _) hd)
      _=_:=by rw [pow_succ];ring

theorem asepFiniteRangeMarkedPoissonIncrementDomination (D:Finset Site) (c:ℕ) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀u,‖F u‖≤M) (d:ℝ) (hd:0≤d)
    (hF:∀u,(F u).re≤d*(asepFiniteRangeMarkedIncrementExp D c u).re) (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowPoisson D p S F t u).re≤
      Real.exp ((∑i∈D,p i)*t)*d*(asepFiniteRangeMarkedIncrementExp D c u).re:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  let A:=R+∑i∈D,p i
  let B:=d*(asepFiniteRangeMarkedIncrementExp D c u).re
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
        _≤(t^k/(k.factorial:ℝ))*((A^k*d)*(asepFiniteRangeMarkedIncrementExp D c u).re):=
          mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedIterateIncrementDomination D c p hp S F d hd hF k u) (by positivity)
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

#print axioms asepFiniteRangeMarkedIncrementExpBulk
#print axioms asepFiniteRangeMarkedIncrementExpTag
#print axioms asepFiniteRangeMarkedIncrementExpGenerator
#print axioms asepFiniteRangeMarkedIterateIncrementDomination
#print axioms asepFiniteRangeMarkedPoissonIncrementDomination
end
end ASEPTwoPin
