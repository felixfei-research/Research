import RubinsteinDukeCurrentRangeFraction

open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem rd_attempt_word_expectation_constant (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(c:ℝ):
    rdAttemptWordExpectation n d k (fun _=>c)=c:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [rdAttemptWordExpectation,ih,←Finset.sum_mul,rdAttemptRate_total]
    have H:((n:ℝ)+2*(2*d+1))≠0:=(rdAttemptTotalRate_pos n d hd).ne'
    field_simp [H]

theorem rd_attempt_word_expectation_mono (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (F G:List (RDAttempt n)→ℝ)(h:∀ as,F as≤G as):
    rdAttemptWordExpectation n d k F≤rdAttemptWordExpectation n d k G:=by
  induction k generalizing F G with
  | zero=>exact h []
  | succ k ih=>
    simp only [rdAttemptWordExpectation]
    apply div_le_div_of_nonneg_right _ (rdAttemptTotalRate_pos n d hd).le
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun as=>h (a::as))) (rdAttemptRate_nonneg d hd a)

theorem rd_attempt_word_expectation_bounds (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (F:List (RDAttempt n)→ℝ)(h:∀ as,0≤F as ∧ F as≤1):
    0≤rdAttemptWordExpectation n d k F ∧ rdAttemptWordExpectation n d k F≤1:=by
  constructor
  · have H:=rd_attempt_word_expectation_mono n d hd k (fun _=>0) F (fun as=>(h as).1)
    simpa [rd_attempt_word_expectation_constant n d hd] using H
  · have H:=rd_attempt_word_expectation_mono n d hd k F (fun _=>1) (fun as=>(h as).2)
    simpa [rd_attempt_word_expectation_constant n d hd] using H

theorem rd_attempt_word_expectation_add (n:ℕ)(d:ℝ)(k:ℕ)
    (F G:List (RDAttempt n)→ℝ):
    rdAttemptWordExpectation n d k (fun as=>F as+G as)=
      rdAttemptWordExpectation n d k F+rdAttemptWordExpectation n d k G:=by
  induction k generalizing F G with
  | zero=>rfl
  | succ k ih=>
    simp only [rdAttemptWordExpectation]
    simp_rw [ih,mul_add,Finset.sum_add_distrib,add_div]

/-- A bad configuration was visited at some prefix of the actual word,
including the starting occupation. -/
def rdWordHit {n:ℕ}(bad:Finset (Fin (n+1))→Prop)(S:Finset (Fin (n+1))):
    List (RDAttempt n)→Prop
 | []=>bad S
 | a::as=>bad S ∨ rdWordHit bad (rdAttemptNext S a) as

noncomputable instance rdWordHitDecidable {n:ℕ}(bad:Finset (Fin (n+1))→Prop)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):Decidable (rdWordHit bad S as):=Classical.propDecidable _

/-- The actual native unmarked hit recursion and actual independent clock
word expectation define exactly the same probability. -/
theorem rd_word_hit_probability_exact (n:ℕ)(d:ℝ)(hd:0≤d)
    (bad:Finset (Fin (n+1))→Prop)[DecidablePred bad](k:ℕ)(S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (fun as=>if rdWordHit bad S as then 1 else 0)=
      rdHitProbability n d bad k S:=by
  classical
  induction k generalizing S with
  | zero=>simp [rdAttemptWordExpectation,rdWordHit,rdHitProbability]
  | succ k ih=>
    rw [rdAttemptWordExpectation,rdHitProbability]
    by_cases h:bad S
    · simp only [h,if_true]
      have E:∀ a:RDAttempt n,(fun as=>if rdWordHit bad S (a::as) then (1:ℝ) else 0)=fun _=>1:=by
        intro a;funext as;simp [rdWordHit,h]
      simp_rw [E,rd_attempt_word_expectation_constant n d hd,mul_one,rdAttemptRate_total]
      exact div_self (rdAttemptTotalRate_pos n d hd).ne'
    · simp only [h,if_false]
      have E:∀ a:RDAttempt n,(fun as=>if rdWordHit bad S (a::as) then (1:ℝ) else 0)=
          fun as=>if rdWordHit bad (rdAttemptNext S a) as then 1 else 0:=by
        intro a;funext as;simp [rdWordHit,h]
      simp_rw [E,ih]
      change _=∑ a:RDAttempt n,rdAttemptProbability d a*rdHitProbability n d bad k (rdAttemptNext S a)
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      unfold rdAttemptProbability rdAttemptTotalRate
      ring

theorem rd_word_not_bad_occupation_band (n:ℕ)(d ε:ℝ)(hε:0≤ε)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdWordHit (rdBadConfiguration n d ε) S as):
    rdOccupationWordBand S (occDensity d*rdLength n) (ε*rdLength n) as:=by
  have hN:0<rdLength n:=rd_length_pos n
  have H:∀ T:Finset (Fin (n+1)),¬rdBadConfiguration n d ε T→
      |(T.card:ℝ)-occDensity d*rdLength n|≤ε*rdLength n:=by
    intro T ht
    unfold rdBadConfiguration at ht
    simp only [not_or,not_le] at ht
    have he: |rdParticleNumber T-occDensity d*rdLength n|/rdLength n<ε:=ht.1
    exact ((div_lt_iff₀ hN).mp he).le
  induction as generalizing S with
  | nil=>exact H S h
  | cons a as ih=>
    change ¬(rdBadConfiguration n d ε S ∨ rdWordHit (rdBadConfiguration n d ε) (rdAttemptNext S a) as) at h
    exact ⟨H S (not_or.mp h).1,ih _ (not_or.mp h).2⟩

#print axioms rd_attempt_word_expectation_constant
#print axioms rd_attempt_word_expectation_mono
#print axioms rd_attempt_word_expectation_bounds
#print axioms rd_attempt_word_expectation_add
#print axioms rd_word_hit_probability_exact
#print axioms rd_word_not_bad_occupation_band
end RubinsteinDuke
