import RubinsteinDukePathKernel
open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- The independent, normalized native attempt-clock law for a fixed
finite number of attempts, integrating a test on the complete word. -/
noncomputable def rdAttemptWordExpectation (n:ℕ)(d:ℝ):
    ℕ→(List (RDAttempt n)→ℝ)→ℝ
 | 0,F=>F []
 | k+1,F=>(∑ a:RDAttempt n,rdAttemptRate d a*
     rdAttemptWordExpectation n d k (fun as=>F (a::as)))/((n:ℝ)+2*(2*d+1))

theorem rd_attempt_word_expectation_zero (n:ℕ)(d:ℝ)(k:ℕ):
    rdAttemptWordExpectation n d k (fun _=>0)=0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [rdAttemptWordExpectation,ih]

theorem rd_attempt_word_expectation_congr (n:ℕ)(d:ℝ)(k:ℕ)
    (F G:List (RDAttempt n)→ℝ)(h:∀ as,F as=G as):
    rdAttemptWordExpectation n d k F=rdAttemptWordExpectation n d k G:=by
  congr 1
  funext as
  exact h as

/-- Word probabilities from the actual killed kernel, with zero payoff
once the physical unique mark has been deleted. -/
theorem rd_actual_killed_iter_word_law (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (S:Finset (Fin (n+1)))(r:Fin (n+1))(hr:r∈S):
    rdKilledIter n d k (fun _=>1) (rdOccMarkToOne n ⟨S,⟨r,hr⟩⟩)=
      rdAttemptWordExpectation n d k
        (fun as=>if rdAttemptWordMark S (some r) as=none then 0 else 1):=by
  induction k generalizing S r with
  | zero=>simp [rdKilledIter,rdAttemptWordExpectation,rdAttemptWordMark]
  | succ k ih=>
    simp only [rdKilledIter,Function.iterate_succ_apply',rdAttemptWordExpectation]
    rw [rd_killed_kernel_eq_attempt_average n d hd]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have H:=rd_attempt_mark_value_exact (rdKilledIter n d k (fun _=>1)) S r hr a
    change rdMarkedAttemptValue (rdKilledIter n d k (fun _=>1)) _ _ = _
    rw [←H]
    have E:=rd_attempt_mark_next_valid S (some r) (by intro i hi; simp at hi; simpa [←hi] using hr) a
    cases hm:rdAttemptMarkNext S (some r) a with
    | none=>
      simp only [hm,rdOptionMarkTest]
      rw [show (fun as=>if rdAttemptWordMark S (some r) (a::as)=none then (0:ℝ) else 1)=(fun _=>0) by
        funext as;simp [rdAttemptWordMark,hm,rd_attempt_word_none]]
      exact (rd_attempt_word_expectation_zero n d k).symm
    | some q=>
      have hq:=E q hm
      simp only [hm,rdOptionMarkTest,hq,dif_pos]
      rw [ih _ _ hq]
      apply rd_attempt_word_expectation_congr
      intro as
      simp [rdAttemptWordMark,hm]

theorem rd_actual_killed_iter_rank_window (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (S:Finset (Fin (n+1)))(r:Fin (n+1))(hr:r∈S):
    rdKilledIter n d k (fun _=>1) (rdOccMarkToOne n ⟨S,⟨r,hr⟩⟩)=
      rdAttemptWordExpectation n d k
        (fun as=>if (rdRankWindow S as).1≤(actualRank S r:ℤ) ∧
                     (actualRank S r:ℤ)≤(rdRankWindow S as).2 then 1 else 0):=by
  rw [rd_actual_killed_iter_word_law n d hd]
  apply rd_attempt_word_expectation_congr
  intro as
  have H:=rd_actual_attempt_word_survival_iff S r hr as
  by_cases h:rdAttemptWordMark S (some r) as=none
  · have hn:¬((rdRankWindow S as).1≤(actualRank S r:ℤ) ∧ (actualRank S r:ℤ)≤(rdRankWindow S as).2):=fun hh=>(H.mpr hh) h
    simp [h,hn]
  · simp [h,H.mp h]

#print axioms rd_attempt_word_expectation_zero
#print axioms rd_actual_killed_iter_word_law
#print axioms rd_actual_killed_iter_rank_window
end RubinsteinDuke
