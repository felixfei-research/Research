import RubinsteinDukeCurrentMaximal
open Finset
namespace RubinsteinDuke

theorem rd_attempt_word_expectation_append (n:ℕ)(d:ℝ)(k l:ℕ)
    (F:List (RDAttempt n)→ℝ):
    rdAttemptWordExpectation n d (k+l) F=
      rdAttemptWordExpectation n d k (fun pre=>
        rdAttemptWordExpectation n d l (fun suf=>F (pre++suf))):=by
  induction k generalizing F with
  | zero=>simp [rdAttemptWordExpectation]
  | succ k ih=>
    rw [Nat.succ_add]
    simp only [rdAttemptWordExpectation]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    rfl

def rdNativeOccupationEnd {n:ℕ}(S:Finset (Fin (n+1))):List (RDAttempt n)→Finset (Fin (n+1))
 | []=>S
 | a::as=>rdNativeOccupationEnd (rdAttemptNext S a) as

theorem rd_native_occupation_append {n:ℕ}(S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    rdNativeOccupationEnd S (xs++ys)=rdNativeOccupationEnd (rdNativeOccupationEnd S xs) ys:=by
  induction xs generalizing S with
  | nil=>rfl
  | cons a as ih=>simp [rdNativeOccupationEnd,ih]

/-- Block bad event on the actual native attempt word, resetting the
current origin at each consecutive block, not the occupation. -/
def rdNativeBlockMaxHit {n:ℕ}(d η:ℝ)(m:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):ℕ→Prop
 | 0=>False
 | r+1=>rdCurrentWordHit d η ⟨S,0,0⟩ (as.take m) ∨
      rdNativeBlockMaxHit d η m (rdNativeOccupationEnd S (as.take m)) (as.drop m) r

noncomputable instance rdNativeBlockMaxHitDecidable {n:ℕ}(d η:ℝ)(m:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(r:ℕ):Decidable (rdNativeBlockMaxHit d η m S as r):=Classical.propDecidable _

theorem rd_native_block_hit_append {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (xs ys:List (RDAttempt n))(h:xs.length=m):
    rdNativeBlockMaxHit d η m S (xs++ys) (r+1)↔
      rdCurrentWordHit d η ⟨S,0,0⟩ xs ∨ rdNativeBlockMaxHit d η m (rdNativeOccupationEnd S xs) ys r:=by
  subst m
  simp [rdNativeBlockMaxHit]

theorem rd_native_block_max_union_bound (n:ℕ)(d η:ℝ)(hd:0≤d)(m r:ℕ)(Q:ℝ)(hQ:0≤Q)
    (h:∀ S:Finset (Fin (n+1)),rdNativeCurrentMaxHit n d η S m≤Q)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d (r*m) (fun as=>if rdNativeBlockMaxHit d η m S as r then 1 else 0)≤(r:ℝ)*Q:=by
  induction r generalizing S with
  | zero=>simp [rdNativeBlockMaxHit,rdAttemptWordExpectation]
  | succ r ih=>
    rw [Nat.succ_mul,add_comm (r*m) m,rd_attempt_word_expectation_append]
    let f:=fun pre:List (RDAttempt n)=>if rdCurrentWordHit d η ⟨S,0,0⟩ pre then (1:ℝ) else 0
    have H:∀ pre:List (RDAttempt n),pre.length=m →
      rdAttemptWordExpectation n d (r*m) (fun suf=>if rdNativeBlockMaxHit d η m S (pre++suf) (r+1) then (1:ℝ) else 0)≤
        f pre+(r:ℝ)*Q:=by
      intro pre hpre
      have H1:∀ suf:List (RDAttempt n),
        (if rdNativeBlockMaxHit d η m S (pre++suf) (r+1) then (1:ℝ) else 0)≤
        f pre+(if rdNativeBlockMaxHit d η m (rdNativeOccupationEnd S pre) suf r then 1 else 0):=by
        intro suf
        simp only [rd_native_block_hit_append d η m r S pre suf hpre]
        unfold f
        by_cases h1:rdCurrentWordHit d η ⟨S,0,0⟩ pre <;>
          by_cases h2:rdNativeBlockMaxHit d η m (rdNativeOccupationEnd S pre) suf r <;> simp [h1,h2] <;> norm_num
      have HH:=rd_attempt_word_expectation_mono n d hd (r*m) _ _ H1
      rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
      exact HH.trans (add_le_add_left (ih (rdNativeOccupationEnd S pre)) _)
    have HH:=rd_attempt_word_expectation_mono_length n d hd m _ _ H
    rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
    have HF:rdAttemptWordExpectation n d m f=rdNativeCurrentMaxHit n d η S m:=
      (rd_current_hit_probability_word_exact n d η hd m ⟨S,0,0⟩).symm
    rw [HF] at HH
    push_cast
    exact HH.trans (by linarith [h S])

/-- Actual finite block union bound using only the physical attempt
dynamics, independently of initial occupation. -/
theorem rd_native_cubic_block_max_union_bound (n:ℕ)(hn:1≤n)(d τ η:ℝ)(hd:0≤d)(hτ:0≤τ)(hη:0<η)
    (m r:ℕ)(hm:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d (r*m) (fun as=>if rdNativeBlockMaxHit d η m S as r then 1 else 0)≤
      (r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4):=
  rd_native_block_max_union_bound n d η hd m r _ (by positivity)
    (fun S=>rd_native_current_cubic_max_bound n hn d τ η hd hτ hη m hm S) S

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_attempt_word_expectation_append
#print axioms RubinsteinDuke.rd_native_block_max_union_bound
#print axioms RubinsteinDuke.rd_native_cubic_block_max_union_bound
