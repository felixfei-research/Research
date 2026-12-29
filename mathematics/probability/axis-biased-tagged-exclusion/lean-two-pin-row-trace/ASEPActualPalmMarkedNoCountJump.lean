import ASEPActualPalmMarkedRationalMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmBulkOnlyRate (p:Fin 4→ℝ) (S:Fin 4→Finset Site):ℝ:=∑i:Fin 4,p i*(S i).card

theorem actualPalmBulkOnlyRateAdd (p:Fin 4→ℝ) (S:Fin 4→Finset Site):
    actualPalmBulkOnlyRate p S+∑i:Fin 4,p i=actualPalmFiniteArrowRate p S:=by
  unfold actualPalmBulkOnlyRate actualPalmFiniteArrowRate
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem actualPalmMarkedBulkCountUnchanged (i:Fin 4) (x:Site) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowUpdate (i,some x) u).2=u.2:=by
  funext j
  rw [actualPalmMarkedArrowCount]
  simp

theorem actualPalmMarkedIterateNoCountLower (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (c:ActualPalmCountRegister) (k:ℕ) (u:ActualPalmMarkedState) (hu:u.2=c):
    (actualPalmBulkOnlyRate p S)^k≤
      (actualPalmMarkedArrowIterate p S (fun z=>if z.2=c then 1 else 0) k u).re:=by
  let B:=actualPalmBulkOnlyRate p S
  have hB:0≤B:=Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (by positivity)
  let F:ActualPalmMarkedObservable:=fun z=>if z.2=c then 1 else 0
  have hF:∀z,0≤(F z).re:=by intro z;unfold F;split_ifs <;> simp
  induction k generalizing u with
  | zero=>simp [actualPalmMarkedArrowIterate,hu]
  | succ k ih=>
    change B^(k+1)≤(actualPalmMarkedArrowIterate p S F (k+1) u).re
    rw [actualPalmMarkedArrowIterate]
    unfold actualPalmMarkedArrowSum
    rw [Complex.re_sum,pow_succ,show B^k*B=∑i:Fin 4,p i*((S i).card*B^k) by unfold B actualPalmBulkOnlyRate;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring]
    apply Finset.sum_le_sum
    intro i _
    rw [Complex.re_ofReal_mul,Complex.add_re,Complex.re_sum]
    apply mul_le_mul_of_nonneg_left _ (hp i)
    calc
      _=∑x∈S i,B^k:=by rw [Finset.sum_const,nsmul_eq_mul]
      _≤∑x∈S i,(actualPalmMarkedArrowIterate p S F k (actualPalmMarkedArrowUpdate (i,some x) u)).re:=
        Finset.sum_le_sum fun x _=>ih _ ((actualPalmMarkedBulkCountUnchanged i x u).trans hu)
      _≤_:=le_add_of_nonneg_right (actualPalmMarkedArrowIterateReNonneg p hp S F hF k _)

theorem actualPalmMarkedPoissonNoCountLower (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (c:ActualPalmCountRegister) (u:ActualPalmMarkedState) (hu:u.2=c) (t:ℝ) (ht:0≤t):
    Real.exp (-(∑i:Fin 4,p i)*t)≤(actualPalmMarkedArrowPoisson p S (fun z=>if z.2=c then 1 else 0) t u).re:=by
  let R:=actualPalmFiniteArrowRate p S
  let B:=actualPalmBulkOnlyRate p S
  let F:ActualPalmMarkedObservable:=fun z=>if z.2=c then 1 else 0
  have hF:∀z,‖F z‖≤1:=by intro z;unfold F;split_ifs <;> simp
  have hsum:=actualPalmMarkedArrowPoissonSummable p hp S F 1 hF t ht u
  unfold actualPalmMarkedArrowPoisson
  rw [Complex.re_ofReal_mul,Complex.re_tsum hsum]
  have H:(∑'n:ℕ,((B*t)^n/(n.factorial:ℝ)))≤
    ∑'n:ℕ,((((t^n/(n.factorial:ℝ)):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F n u).re:=by
    apply Summable.tsum_le_tsum _ (Real.summable_pow_div_factorial _) (Complex.reCLM.summable hsum)
    intro n
    change (B*t)^n/(n.factorial:ℝ)≤((((t^n/(n.factorial:ℝ)):ℝ):ℂ)*actualPalmMarkedArrowIterate p S F n u).re
    rw [Complex.re_ofReal_mul,mul_pow]
    calc
      _=(t^n/(n.factorial:ℝ))*B^n:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (actualPalmMarkedIterateNoCountLower p hp S c n u hu) (by positivity)
  have hE:(∑'n:ℕ,((B*t)^n/(n.factorial:ℝ)))=Real.exp (B*t):=by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [hE] at H
  change _≤Real.exp (-(R*t))*_
  calc
    _=Real.exp (-(R*t))*Real.exp (B*t):=by
      rw [←Real.exp_add]
      congr 1
      have h:=actualPalmBulkOnlyRateAdd p S
      change B+∑i:Fin 4,p i=R at h
      rw [←h];ring
    _≤_:=mul_le_mul_of_nonneg_left H (Real.exp_pos _).le

#print axioms actualPalmBulkOnlyRateAdd
#print axioms actualPalmMarkedBulkCountUnchanged
#print axioms actualPalmMarkedIterateNoCountLower
#print axioms actualPalmMarkedPoissonNoCountLower
end
end ASEPTwoPin
