import RubinsteinDukeIntegratedBracket

open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- Discrepancies between two occupation chains driven by common attempt clocks
are swapped in the bulk and erased by either reset at that boundary. -/
def rdDiscrepancyNext {n : ℕ} (D : Finset (Fin (n+1))) : RDAttempt n → Finset (Fin (n+1))
  | Sum.inl i => D.map (Equiv.swap i.castSucc i.succ).toEmbedding
  | Sum.inr i => if i=0 ∨ i=1 then D.erase 0 else D.erase (Fin.last n)

theorem rdAttemptNext_monotone {n : ℕ} (S T : Finset (Fin (n+1))) (h : S⊆T) (a : RDAttempt n) :
    rdAttemptNext S a ⊆ rdAttemptNext T a := by
  cases a with
  | inl i => simp only [rdAttemptNext]; exact Finset.map_subset_map.mpr h
  | inr i =>
    fin_cases i <;> simp [rdAttemptNext]
    all_goals first | exact Finset.insert_subset_insert _ h | exact Finset.erase_subset_erase _ h

theorem rdActual_common_clock_discrepancy {n : ℕ} (S T : Finset (Fin (n+1))) (a : RDAttempt n) :
    rdAttemptNext T a \ rdAttemptNext S a = rdDiscrepancyNext (T\S) a := by
  cases a with
  | inl i =>
    ext r
    simp [rdAttemptNext,rdDiscrepancyNext,Finset.mem_map_equiv,Finset.mem_sdiff]
  | inr i =>
    fin_cases i <;> ext r <;> simp [rdAttemptNext,rdDiscrepancyNext,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_erase] <;> tauto

theorem rdDiscrepancyBarrier_erase (n : ℕ) (D : Finset (Fin (n+1))) (i : Fin (n+1)) :
    subsetBarrier n (D.erase i)-subsetBarrier n D = if i∈D then -siteBarrier n i else 0 := by
  by_cases h : i∈D
  · unfold subsetBarrier
    have hh := Finset.sum_erase_add D (siteBarrier n) h
    rw [if_pos h]
    linarith
  · rw [if_neg h,Finset.erase_eq_of_notMem h,sub_self]

theorem rdDiscrepancyBarrier_swap (n : ℕ) (D : Finset (Fin (n+1))) (i : Fin n) :
    subsetBarrier n (D.map (Equiv.swap i.castSucc i.succ).toEmbedding)-subsetBarrier n D =
    ∑ r ∈ D,(siteBarrier n (Equiv.swap i.castSucc i.succ r)-siteBarrier n r) := by
  unfold subsetBarrier
  rw [Finset.sum_map,← Finset.sum_sub_distrib]
  rfl

theorem rdDiscrepancyBarrier_rate (n : ℕ) (d : ℝ) (D : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n,rdAttemptRate d a *
      (subsetBarrier n (rdDiscrepancyNext D a)-subsetBarrier n D) =
    ∑ r ∈ D, ((∑ i : Fin n, (siteBarrier n (Equiv.swap i.castSucc i.succ r)-siteBarrier n r)) +
      (if (0:Fin (n+1))=r then -(2*d+1)*siteBarrier n r else 0) +
      (if Fin.last n=r then -(2*d+1)*siteBarrier n r else 0)) := by
  rw [Fintype.sum_sum_type]
  simp only [rdAttemptRate,rdDiscrepancyNext,one_mul,rdDiscrepancyBarrier_swap]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  simp [Fin.sum_univ_succ]
  have hEnd (i : Fin (n+1)) :
      (2*d+1)*(subsetBarrier n (D.erase i)-subsetBarrier n D) =
        ∑ r ∈ D, if i=r then -(2*d+1)*siteBarrier n r else 0 := by
    rw [rdDiscrepancyBarrier_erase]
    by_cases hi : i∈D
    · rw [if_pos hi,Finset.sum_eq_single i,if_pos rfl]
      · ring
      · intro r _ hr; simp [Ne.symm hr]
      · simp [hi]
    · rw [if_neg hi,mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro r hr
      have hn : i≠r := fun h => hi (h ▸ hr)
      simp [hn]
  have hl := hEnd 0
  have hr := hEnd (Fin.last n)
  simp at hl hr
  nlinarith only [hl,hr]

theorem rdDiscrepancyBarrier_rate_decay (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (D : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n,rdAttemptRate d a *
      (subsetBarrier n (rdDiscrepancyNext D a)-subsetBarrier n D) ≤
      -(2/((n:ℝ)+2)^2)*subsetBarrier n D := by
  rw [rdDiscrepancyBarrier_rate]
  calc
    _ ≤ ∑ r ∈ D,-(2/((n:ℝ)+2)^2)*siteBarrier n r := by
      apply Finset.sum_le_sum
      intro r _
      have h := singleton_barrier_killed n d hd r
      refine h.trans ?_
      have hden : 0 < ((n:ℝ)+2)^2 := by positivity
      have hu := siteBarrier_upper n r
      have hh := (div_le_iff₀ hden).mpr (show 2*siteBarrier n r ≤ 2*((n:ℝ)+2)^2 by linarith)
      rw [show -(2/((n:ℝ)+2)^2)*siteBarrier n r = -(2*siteBarrier n r/((n:ℝ)+2)^2) by ring]
      linarith
    _ = _ := by rw [subsetBarrier,Finset.mul_sum]

noncomputable def rdDiscrepancyKernel (n : ℕ) (d : ℝ)
    (F : Finset (Fin (n+1)) → ℝ) (D : Finset (Fin (n+1))) : ℝ :=
  ∑ a : RDAttempt n,rdAttemptProbability d a*F (rdDiscrepancyNext D a)

theorem rdDiscrepancyKernel_mono (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F G : Finset (Fin (n+1)) → ℝ) (h : ∀ D,F D≤G D) (D : Finset (Fin (n+1))) :
    rdDiscrepancyKernel n d F D ≤ rdDiscrepancyKernel n d G D :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h _) (rdAttemptProbability_nonnegative d hd a))

theorem rdDiscrepancyKernel_const_mul (n : ℕ) (d c : ℝ)
    (F : Finset (Fin (n+1)) → ℝ) (D : Finset (Fin (n+1))) :
    rdDiscrepancyKernel n d (fun D => c*F D) D = c*rdDiscrepancyKernel n d F D := by
  unfold rdDiscrepancyKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def rdDiscrepancyContraction (n : ℕ) (d : ℝ) : ℝ :=
  1-(2/((n:ℝ)+2)^2)/rdAttemptTotalRate n d

theorem rdDiscrepancyContraction_bounds (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    0 ≤ rdDiscrepancyContraction n d ∧ rdDiscrepancyContraction n d ≤ 1 := by
  have hΛ := rdAttemptTotalRate_pos n d hd
  have hΛ2 : 2 ≤ rdAttemptTotalRate n d := by unfold rdAttemptTotalRate; nlinarith
  have hden : 0 < ((n:ℝ)+2)^2 := by positivity
  have hden4 : 4 ≤ ((n:ℝ)+2)^2 := by nlinarith [show 0 ≤ (n:ℝ) by positivity]
  have hfrac : 2/((n:ℝ)+2)^2 ≤ rdAttemptTotalRate n d :=
    (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hΛ2) (sub_nonneg.mpr hden4)])
  unfold rdDiscrepancyContraction
  refine ⟨sub_nonneg.mpr ((div_le_one hΛ).mpr hfrac),?_⟩
  have hh : 0 ≤ (2/((n:ℝ)+2)^2)/rdAttemptTotalRate n d := by positivity
  linarith

theorem rdDiscrepancyKernel_barrier_contraction (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (D : Finset (Fin (n+1))) :
    rdDiscrepancyKernel n d (subsetBarrier n) D ≤ rdDiscrepancyContraction n d * subsetBarrier n D := by
  let Λ := rdAttemptTotalRate n d
  let U := subsetBarrier n
  have hΛ : 0 < Λ := rdAttemptTotalRate_pos n d hd
  have h := rdDiscrepancyBarrier_rate_decay n d hd D
  have hdiv := div_le_div_of_nonneg_right h hΛ.le
  rw [Finset.sum_div] at hdiv
  have he (a : RDAttempt n) :
      rdAttemptRate d a*(U (rdDiscrepancyNext D a)-U D)/Λ =
        rdAttemptProbability d a*U (rdDiscrepancyNext D a)-rdAttemptProbability d a*U D := by
    unfold rdAttemptProbability Λ
    ring
  change (∑ a : RDAttempt n,rdAttemptRate d a*(U (rdDiscrepancyNext D a)-U D)/Λ) ≤
    -(2/((n:ℝ)+2)^2)*U D/Λ at hdiv
  simp_rw [he] at hdiv
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul] at hdiv
  unfold rdDiscrepancyKernel rdDiscrepancyContraction
  change (∑ a : RDAttempt n,rdAttemptProbability d a*U (rdDiscrepancyNext D a)) ≤
    (1-(2/((n:ℝ)+2)^2)/Λ)*U D
  calc
    _ = ((∑ a : RDAttempt n,rdAttemptProbability d a*U (rdDiscrepancyNext D a))-U D)+U D := by ring
    _ ≤ -(2/((n:ℝ)+2)^2)*U D/Λ + U D := add_le_add_right hdiv _
    _ = _ := by ring

noncomputable def rdDiscrepancyIter (n : ℕ) (d : ℝ) (k : ℕ) (F : Finset (Fin (n+1)) → ℝ) :
    Finset (Fin (n+1)) → ℝ :=
  match k with
  | 0 => F
  | k+1 => rdDiscrepancyKernel n d (rdDiscrepancyIter n d k F)

theorem rdDiscrepancyIter_barrier_decay (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ)
    (D : Finset (Fin (n+1))) :
    rdDiscrepancyIter n d k (subsetBarrier n) D ≤
      (rdDiscrepancyContraction n d)^k * subsetBarrier n D := by
  have hq := (rdDiscrepancyContraction_bounds n d hd).1
  induction k generalizing D with
  | zero => simp [rdDiscrepancyIter]
  | succ k ih =>
    rw [rdDiscrepancyIter]
    refine (rdDiscrepancyKernel_mono n d hd _ _ ih D).trans ?_
    rw [rdDiscrepancyKernel_const_mul]
    exact (mul_le_mul_of_nonneg_left (rdDiscrepancyKernel_barrier_contraction n d hd D) (pow_nonneg hq k)).trans
      (by rw [pow_succ,mul_assoc])

end RubinsteinDuke

#print axioms RubinsteinDuke.rdAttemptNext_monotone
#print axioms RubinsteinDuke.rdActual_common_clock_discrepancy
#print axioms RubinsteinDuke.rdDiscrepancyBarrier_rate
#print axioms RubinsteinDuke.rdDiscrepancyKernel_barrier_contraction
#print axioms RubinsteinDuke.rdDiscrepancyIter_barrier_decay
