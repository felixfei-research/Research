import FA1FInteriorOnlyGenerator
open scoped BigOperators Topology
noncomputable section
namespace FA1FFront

/-- A rate-one boundary clock has mark true with probability q and
false with probability 1-q. A false ring moves the front only if the
first environment bit is vacant. -/
def boundaryAttempt (b : Bool) (x : State) : State × ℤ :=
  if b then (push x,1) else (pop x, if x 0 then -1 else 0)

lemma boundaryAttempt_finite_actual (N : ℕ) (b : Bool) (u : FiniteState N) :
    (restrictState N (boundaryAttempt b (extendState N u)).1,
      (boundaryAttempt b (extendState N u)).2) =
    (applyAction (none,b) u,actionDisplacement (none,b) u) := by
  cases b <;> rfl

lemma boundaryAttempt_finite_stable {m N : ℕ} (hm : m<N) (b : Bool) (x : State) :
    restrictState m (boundaryAttempt b (extendState N (restrictState N x))).1 =
      restrictState m (boundaryAttempt b x).1 ∧
    (boundaryAttempt b (extendState N (restrictState N x))).2 =
      (boundaryAttempt b x).2 := by
  have hbit := extend_restrict_eq x (i:=0) (by omega : 0<N)
  cases b
  · refine ⟨?_,?_⟩
    · ext i
      change pop (extendState N (restrictState N x)) i.val=pop x i.val
      unfold pop
      rw [hbit]
      by_cases he : x 0
      · simpa [he] using (extend_restrict_eq x (i:=i.val+1) (by omega : i.val+1<N))
      · simpa [he] using (extend_restrict_eq x (i:=i.val) (by omega : i.val<N))
    · simp [boundaryAttempt,hbit]
  · refine ⟨?_,rfl⟩
    ext i
    change push (extendState N (restrictState N x)) i.val=push x i.val
    generalize hj : i.val = j
    cases j with
    | zero => rfl
    | succ j =>
      change extendState N (restrictState N x) j=x j
      exact extend_restrict_eq x (by omega)

#print axioms boundaryAttempt_finite_actual
#print axioms boundaryAttempt_finite_stable
end FA1FFront
