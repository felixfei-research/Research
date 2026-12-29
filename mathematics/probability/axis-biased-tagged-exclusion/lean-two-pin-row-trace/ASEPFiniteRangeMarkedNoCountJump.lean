import ASEPFiniteRangeMarkedPoissonMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeBulkOnlyRate (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):ℝ:=∑i∈D,p i*(S i).card

theorem asepFiniteRangeBulkOnlyRateAdd (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):
    asepFiniteRangeBulkOnlyRate D p S+∑i∈D,p i=asepFiniteRangeFiniteArrowRate D p S:=by
  unfold asepFiniteRangeBulkOnlyRate asepFiniteRangeFiniteArrowRate
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem asepFiniteRangeMarkedBulkCountUnchanged (D:Finset Site) (i:Site) (x:Site) (u:(ASEPFiniteRangeMarkedState D)):
    (asepFiniteRangeMarkedArrowUpdate D (i,some x) u).2=u.2:=by
  funext j
  rw [asepFiniteRangeMarkedArrowCount]
  simp

theorem asepFiniteRangeMarkedIterateNoCountLower (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (c:(ASEPFiniteRangeCountRegister D)) (k:ℕ) (u:(ASEPFiniteRangeMarkedState D)) (hu:u.2=c):
    (asepFiniteRangeBulkOnlyRate D p S)^k≤
      (asepFiniteRangeMarkedArrowIterate D p S (fun z=>if z.2=c then 1 else 0) k u).re:=by
  let B:=asepFiniteRangeBulkOnlyRate D p S
  have hB:0≤B:=Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (by positivity)
  let F:(ASEPFiniteRangeMarkedObservable D):=fun z=>if z.2=c then 1 else 0
  have hF:∀z,0≤(F z).re:=by intro z;unfold F;split_ifs <;> simp
  induction k generalizing u with
  | zero=>simp [asepFiniteRangeMarkedArrowIterate,hu]
  | succ k ih=>
    change B^(k+1)≤(asepFiniteRangeMarkedArrowIterate D p S F (k+1) u).re
    rw [asepFiniteRangeMarkedArrowIterate]
    unfold asepFiniteRangeMarkedArrowSum
    rw [Complex.re_sum,pow_succ,show B^k*B=∑i∈D,p i*((S i).card*B^k) by unfold B asepFiniteRangeBulkOnlyRate;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring]
    apply Finset.sum_le_sum
    intro i _
    rw [Complex.re_ofReal_mul,Complex.add_re,Complex.re_sum]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    calc
      _=∑x∈S i,B^k:=by rw [Finset.sum_const,nsmul_eq_mul]
      _≤∑x∈S i,(asepFiniteRangeMarkedArrowIterate D p S F k (asepFiniteRangeMarkedArrowUpdate D (i,some x) u)).re:=
        Finset.sum_le_sum fun x _=>ih _ ((asepFiniteRangeMarkedBulkCountUnchanged D i x u).trans hu)
      _≤_:=le_add_of_nonneg_right (asepFiniteRangeMarkedArrowIterateReNonneg D p hp S F hF k _)

theorem asepFiniteRangeMarkedPoissonNoCountLower (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (c:(ASEPFiniteRangeCountRegister D)) (u:(ASEPFiniteRangeMarkedState D)) (hu:u.2=c) (t:ℝ) (ht:0≤t):
    Real.exp (-(∑i∈D,p i)*t)≤(asepFiniteRangeMarkedArrowPoisson D p S (fun z=>if z.2=c then 1 else 0) t u).re:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  let B:=asepFiniteRangeBulkOnlyRate D p S
  let F:(ASEPFiniteRangeMarkedObservable D):=fun z=>if z.2=c then 1 else 0
  have hF:∀z,‖F z‖≤1:=by intro z;unfold F;split_ifs <;> simp
  have hsum:=asepFiniteRangeMarkedArrowPoissonSummable D p hp S F 1 hF t ht u
  unfold asepFiniteRangeMarkedArrowPoisson
  rw [Complex.re_ofReal_mul,Complex.re_tsum hsum]
  have H:(∑'n:ℕ,((B*t)^n/(n.factorial:ℝ)))≤
    ∑'n:ℕ,((((t^n/(n.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n u).re:=by
    apply Summable.tsum_le_tsum _ (Real.summable_pow_div_factorial _) (Complex.reCLM.summable hsum)
    intro n
    change (B*t)^n/(n.factorial:ℝ)≤((((t^n/(n.factorial:ℝ)):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n u).re
    rw [Complex.re_ofReal_mul,mul_pow]
    calc
      _=(t^n/(n.factorial:ℝ))*B^n:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (asepFiniteRangeMarkedIterateNoCountLower D p hp S c n u hu) (by positivity)
  have hE:(∑'n:ℕ,((B*t)^n/(n.factorial:ℝ)))=Real.exp (B*t):=by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [hE] at H
  change _≤Real.exp (-(R*t))*_
  calc
    _=Real.exp (-(R*t))*Real.exp (B*t):=by
      rw [←Real.exp_add]
      congr 1
      have h:=asepFiniteRangeBulkOnlyRateAdd D p S
      change B+∑i∈D,p i=R at h
      rw [←h];ring
    _≤_:=mul_le_mul_of_nonneg_left H (Real.exp_pos _).le

#print axioms asepFiniteRangeBulkOnlyRateAdd
#print axioms asepFiniteRangeMarkedBulkCountUnchanged
#print axioms asepFiniteRangeMarkedIterateNoCountLower
#print axioms asepFiniteRangeMarkedPoissonNoCountLower
end
end ASEPTwoPin
