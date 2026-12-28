import RubinsteinDukeKilledSemigroupComposition
open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem rd_marked_attempt_occ_domination {n:ℕ}(f:RDOneMark n→ℝ)(F:Finset (Fin (n+1))→ℝ)
    (hF:∀ S,0≤F S)(hf:∀ p,f p≤F p.val.1)(p:RDOneMark n)(a:RDAttempt n):
    rdMarkedAttemptValue f p a≤F (rdAttemptNext p.val.1 a):=by
  obtain ⟨⟨S,r⟩,hr⟩:∃ x:RDOccMarkPair n,rdOccMarkToOne n x=p:=(rdOccMarkEquiv n).surjective p
  subst p
  change rdMarkedAttemptValue f (rdOccMarkToOne n ⟨S,r⟩) a≤F (rdAttemptNext S a)
  rw [←rd_attempt_mark_value_exact f S r.val r.property a]
  have H:=rd_attempt_mark_next_valid S (some r.val) (by intro i hi; simp at hi;simpa [←hi] using r.property) a
  cases hm:rdAttemptMarkNext S (some r.val) a with
  | none=>simpa [rdOptionMarkTest,hm] using hF (rdAttemptNext S a)
  | some q=>
    have hq:=H q hm
    simp only [hm,rdOptionMarkTest,hq,dif_pos]
    exact hf _

theorem rd_killed_iter_occ_domination (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (f:RDOneMark n→ℝ)(F:Finset (Fin (n+1))→ℝ)
    (hF:∀ S,0≤F S ∧ F S≤1)(hf:∀ p,f p≤F p.val.1)(p:RDOneMark n):
    rdKilledIter n d k f p≤rdOccIter n d k F p.val.1:=by
  induction k generalizing p with
  | zero=>exact hf p
  | succ k ih=>
    rw [rdOccIter]
    simp only [rdKilledIter,Function.iterate_succ_apply']
    rw [rd_killed_kernel_eq_attempt_average n d hd]
    change _≤∑ a:RDAttempt n,rdAttemptProbability d a*rdOccIter n d k F (rdAttemptNext p.val.1 a)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro a _
    have H:=rd_marked_attempt_occ_domination (rdKilledIter n d k f) (rdOccIter n d k F)
      (fun S=>(rdOccIter_test_interval n d hd k F hF S).1) ih p a
    change rdAttemptRate d a*rdMarkedAttemptValue (rdKilledIter n d k f) p a/rdAttemptTotalRate n d≤
      rdAttemptRate d a/rdAttemptTotalRate n d*rdOccIter n d k F (rdAttemptNext p.val.1 a)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (rdAttemptRate_nonneg d hd a))
      (rdAttemptTotalRate_pos n d hd).le

/-- Killing a mark can only decrease a nonnegative test bounded above
by a genuine occupation test. This holds after actual Poisson mixing. -/
theorem rd_killed_poisson_occ_domination (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)
    (f:RDOneMark n→ℝ)(F:Finset (Fin (n+1))→ℝ)
    (hF:∀ S,0≤F S ∧ F S≤1)(hf:∀ p,f p≤F p.val.1)(p:RDOneMark n):
    rdKilledPoisson n d t f p≤rdPoissonOccExpectation n d (rdAttemptTotalRate n d*t) F p.val.1:=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  change (∑' k,rdPoissonMass lam k*rdKilledIter n d k f p)≤∑' k,rdPoissonMass lam k*rdOccIter n d k F p.val.1
  exact Summable.tsum_le_tsum (fun k=>mul_le_mul_of_nonneg_left
    (rd_killed_iter_occ_domination n d hd k f F hF hf p) (rdPoissonMass_nonnegative lam hlam k))
    (rd_killed_poisson_summable n d t hd ht f p)
    (rd_poisson_weighted_bounded_summable lam hlam _ (fun k=>rdOccIter_test_interval n d hd k F hF p.val.1))

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_marked_attempt_occ_domination
#print axioms RubinsteinDuke.rd_killed_iter_occ_domination
#print axioms RubinsteinDuke.rd_killed_poisson_occ_domination
