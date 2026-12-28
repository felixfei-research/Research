import RubinsteinDukeCurrentFourthMoment
open Finset
namespace RubinsteinDuke

theorem rd_current_kernel_scaled_fourth_submartingale (n:ℕ)(d:ℝ)(hd:0≤d)(X:RDCurrentState n):
    (rdCurrentScale n X)^4≤rdCurrentKernel n d (fun Y=>(rdCurrentScale n Y)^4) X:=by
  let x:=rdCurrentScale n X
  let u:=fun a:RDAttempt n=>rdAttemptCurrentIncrement d X.occupation a/rdLength n
  change x^4≤∑ a:RDAttempt n,rdAttemptProbability d a*((X.current+rdAttemptCurrentIncrement d X.occupation a)/rdLength n)^4
  simp_rw [add_div]
  change x^4≤∑ a:RDAttempt n,rdAttemptProbability d a*(x+u a)^4
  have H:∀ a:RDAttempt n,
      rdAttemptProbability d a*x^4+4*x^3*(rdAttemptProbability d a*u a)≤
        rdAttemptProbability d a*(x+u a)^4:=by
    intro a
    have h:x^4+4*x^3*u a≤(x+u a)^4:=by
      have E:(x+u a)^4-(x^4+4*x^3*u a)=(u a)^2*((u a+2*x)^2+2*x^2):=by ring
      have P:0≤(u a)^2*((u a+2*x)^2+2*x^2):=by positivity
      linarith
    calc
      _=rdAttemptProbability d a*(x^4+4*x^3*u a):=by ring
      _≤_:=mul_le_mul_of_nonneg_left h (rdAttemptProbability_nonnegative d hd a)
  have HH:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>H a)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,rdAttemptProbability_sum n d hd,one_mul] at HH
  have h0:∑ a:RDAttempt n,rdAttemptProbability d a*u a=0:=rd_scaled_step_zero n d hd _
  rw [h0,mul_zero,add_zero] at HH
  exact HH

theorem rd_current_iter_scaled_fourth_submartingale (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(X:RDCurrentState n):
    (rdCurrentScale n X)^4≤rdCurrentIter n d k (fun Y=>(rdCurrentScale n Y)^4) X:=by
  induction k generalizing X with
  | zero=>rfl
  | succ k ih=>
    exact (rd_current_kernel_scaled_fourth_submartingale n d hd X).trans
      (rd_current_kernel_mono n d hd _ _ ih X)

def rdCurrentWordHit {n:ℕ}(d η:ℝ)(X:RDCurrentState n):
    List (RDAttempt n)→Prop
 | []=>η < |rdCurrentScale n X|
 | a::as=>η < |rdCurrentScale n X| ∨ rdCurrentWordHit d η (rdAttemptCurrentNext d X a) as

noncomputable instance rdCurrentWordHitDecidable {n:ℕ}(d η:ℝ)(X:RDCurrentState n)(as:List (RDAttempt n)):
    Decidable (rdCurrentWordHit d η X as):=Classical.propDecidable _

noncomputable def rdCurrentHitProb (n:ℕ)(d η:ℝ):ℕ→RDCurrentState n→ℝ
 | 0=>fun X=>if η < |rdCurrentScale n X| then 1 else 0
 | k+1=>fun X=>if η < |rdCurrentScale n X| then 1 else
      rdCurrentKernel n d (rdCurrentHitProb n d η k) X

theorem rd_current_hit_probability_word_exact (n:ℕ)(d η:ℝ)(hd:0≤d)(k:ℕ)(X:RDCurrentState n):
    rdCurrentHitProb n d η k X=
      rdAttemptWordExpectation n d k (fun as=>if rdCurrentWordHit d η X as then 1 else 0):=by
  induction k generalizing X with
  | zero=>rfl
  | succ k ih=>
    by_cases H:η < |rdCurrentScale n X|
    · simp only [rdCurrentHitProb,H,if_true]
      have h:∀ as:List (RDAttempt n),as.length=k+1 →
        (if rdCurrentWordHit d η X as then (1:ℝ) else 0)=1:=by
        intro as has
        cases as with
        | nil=>simp at has
        | cons a as=>simp [rdCurrentWordHit,H]
      have HH:=rd_attempt_word_expectation_mono_length n d hd (k+1) _ (fun _=>1)
        (fun as has=>(h as has).le)
      have HG:=rd_attempt_word_expectation_mono_length n d hd (k+1) (fun _=>1) _
        (fun as has=>(h as has).ge)
      rw [rd_attempt_word_expectation_constant n d hd] at HH HG
      exact le_antisymm HG HH
    · simp only [rdCurrentHitProb,H,if_false,rdAttemptWordExpectation]
      change (∑ a:RDAttempt n,rdAttemptProbability d a*rdCurrentHitProb n d η k (rdAttemptCurrentNext d X a))=_
      simp_rw [ih,rdCurrentWordHit,H,false_or,rdAttemptProbability,div_mul_eq_mul_div,←Finset.sum_div]
      rfl

/-- Native finite maximal fourth-moment inequality, derived by first
hitting and the actual fourth-power submartingale, not by assuming a
probability-space process. -/
theorem rd_current_hit_fourth_bound (n:ℕ)(d η:ℝ)(hd:0≤d)(hη:0<η)(k:ℕ)(X:RDCurrentState n):
    η^4*rdCurrentHitProb n d η k X≤
      rdCurrentIter n d k (fun Y=>(rdCurrentScale n Y)^4) X:=by
  induction k generalizing X with
  | zero=>
    simp only [rdCurrentHitProb,rdCurrentIter]
    split_ifs with h
    · rw [mul_one,←show |rdCurrentScale n X|^4=(rdCurrentScale n X)^4 by
        rw [←abs_pow,abs_of_nonneg (by positivity)]]
      exact pow_le_pow_left₀ hη.le h.le _
    · rw [mul_zero];positivity
  | succ k ih=>
    by_cases H:η < |rdCurrentScale n X|
    · simp only [rdCurrentHitProb,H,if_true,mul_one]
      have Hx:η^4≤(rdCurrentScale n X)^4:=by
        rw [←show |rdCurrentScale n X|^4=(rdCurrentScale n X)^4 by
          rw [←abs_pow,abs_of_nonneg (by positivity)]]
        exact pow_le_pow_left₀ hη.le H.le _
      exact Hx.trans (rd_current_iter_scaled_fourth_submartingale n d hd (k+1) X)
    · simp only [rdCurrentHitProb,H,if_false,rdCurrentIter]
      have h:=rd_current_kernel_mono n d hd (η^4 • rdCurrentHitProb n d η k)
        (rdCurrentIter n d k (fun Y=>(rdCurrentScale n Y)^4)) ih X
      rw [map_smul,Pi.smul_apply,smul_eq_mul] at h
      exact h

/-- Maximal event of the actual native weighted current, initialized
with zero current but arbitrary occupation. -/
noncomputable def rdNativeCurrentMaxHit (n:ℕ)(d η:ℝ)(S:Finset (Fin (n+1)))(k:ℕ):ℝ:=
    rdCurrentHitProb n d η k ⟨S,0,0⟩

theorem rd_native_current_max_fourth_bound (n:ℕ)(hn:1≤n)(d η:ℝ)(hd:0≤d)(hη:0<η)
    (S:Finset (Fin (n+1)))(k:ℕ):
    rdNativeCurrentMaxHit n d η S k≤4*(k:ℝ)^2*(rdScaledJumpBound n)^4/η^4:=by
  have H:=rd_current_hit_fourth_bound n d η hd hη k (⟨S,0,0⟩:RDCurrentState n)
  have HH:=rd_current_iter_scaled_fourth_bound n hn d hd k (⟨S,0,0⟩:RDCurrentState n)
  simp [rdCurrentScale] at HH
  apply (le_div_iff₀ (pow_pos hη _)).mpr
  unfold rdNativeCurrentMaxHit
  rw [mul_comm]
  exact H.trans HH

theorem rd_native_current_cubic_max_bound (n:ℕ)(hn:1≤n)(d τ η:ℝ)(hd:0≤d)(hτ:0≤τ)(hη:0<η)
    (k:ℕ)(hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    rdNativeCurrentMaxHit n d η S k≤64*(1+2*(2*d+1))^2*τ^2/η^4:=by
  have H:=rd_current_hit_fourth_bound n d η hd hη k (⟨S,0,0⟩:RDCurrentState n)
  have H4:=rd_native_word_cubic_fourth_bound n hn d τ hd hτ k hk S
  rw [rd_current_iter_exact_word] at H
  simp only [rdCurrentScale,rd_augmented_word_current,zero_add] at H
  apply (le_div_iff₀ (pow_pos hη _)).mpr
  unfold rdNativeCurrentMaxHit
  rw [mul_comm]
  exact H.trans H4

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_current_kernel_scaled_fourth_submartingale
#print axioms RubinsteinDuke.rd_current_hit_probability_word_exact
#print axioms RubinsteinDuke.rd_current_hit_fourth_bound
#print axioms RubinsteinDuke.rd_native_current_cubic_max_bound
