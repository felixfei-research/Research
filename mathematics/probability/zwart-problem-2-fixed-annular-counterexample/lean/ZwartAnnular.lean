import Init
namespace ZwartAnnular
inductive Mark (R : Type) where
  | tick (dt : R)
  | arrival (residual : R)
  | departure (position : Nat)
def mixed (cut : Nat → Nat) (idx : Nat → Nat) (n : Nat) : Bool :=
  let j := idx n
  if cut j ≤ n ∧ n < cut (j+1) then j % 2 == 0 else false
def step {R : Type} (p : Nat → Bool) (serve : Bool → R → List R → List R)
    (insert : Bool → R → List R → List R) (q : List R) : Mark R → List R
  | .tick dt => serve (p q.length) dt q
  | .arrival x => insert (p (q.length+1)) x q
  | .departure i => q.eraseIdx i
def trace {S M : Type} (f : S → M → S) (q : S) : List M → List S
  | [] => [q]
  | m::ms => q :: trace f (f q m) ms
def stopped {S M : Type} (ok : S → Bool) (f : S → M → S) (q : S) :
    List M → List S × Option Nat
  | [] => if ok q then ([q], none) else ([], some 0)
  | m::ms => if ok q then
      let (xs, exit) := stopped ok f (f q m) ms
      (q::xs, exit.map Nat.succ)
    else ([], some 0)
theorem stopped_eq {S M : Type} (ok : S → Bool) (f g : S → M → S)
    (h : ∀ q m, ok q = true →
      (ok (f q m) = ok (g q m)) ∧ (ok (f q m) = true → f q m = g q m))
    (q : S) (ms : List M) : stopped ok f q ms = stopped ok g q ms := by
  induction ms generalizing q with
  | nil => rfl
  | cons m ms ih =>
    cases H : ok q with
    | false => simp [stopped,H]
    | true =>
      obtain ⟨ha,hb⟩ := h q m H
      cases Hf : ok (f q m) with
      | true => simp [stopped,H,hb Hf,ih]
      | false =>
        have Hg : ok (g q m) = false := ha.symm.trans Hf
        cases ms <;> simp [stopped,H,Hf,Hg]
theorem observable_eq {S M V : Type} [Zero V] (ok : S → Bool) (f g : S → M → S)
    (h : ∀ q m, ok q = true →
      (ok (f q m) = ok (g q m)) ∧ (ok (f q m) = true → f q m = g q m))
    (F : List S → V) (hs : ∀ xs, F xs ≠ 0 → ∀ x ∈ xs, ok x = true)
    (q : S) (ms : List M) : F (trace f q ms) = F (trace g q ms) := by
  have replay (a b : S → M → S)
      (hab : ∀ q m, ok q = true → ok (a q m) = true → a q m = b q m)
      (q : S) (ms : List M) :
      (∀ x ∈ trace a q ms, ok x = true) → trace a q ms = trace b q ms := by
    induction ms generalizing q with
    | nil => simp [trace]
    | cons m ms ih =>
      intro hs
      have head (s : S) (l : List M) : s ∈ trace a s l := by cases l <;> simp [trace]
      have hq := hs q (head q (m::ms))
      have htail : ∀ x ∈ trace a (a q m) ms, ok x = true := by
        intro x hx
        exact hs x (by simp [trace, hx])
      have he := hab q m hq (htail _ (head _ _))
      simp [trace, ← he, ih _ htail]
  by_cases hf : F (trace f q ms) = 0
  · by_cases hg : F (trace g q ms) = 0
    · rw [hf,hg]
    · rw [replay g f (fun q m hq hg => ((h q m hq).2 ((h q m hq).1.trans hg)).symm)
          q ms (hs _ hg)]
  · rw [replay f g (fun q m hq hf => (h q m hq).2 hf) q ms (hs _ hf)]
theorem annular_replay {R V : Type} [Zero V] (cut idx : Nat → Nat) (j lo hi : Nat)
    (inside : ∀ n, lo ≤ n → n ≤ hi → idx n = j ∧ cut j ≤ n ∧ n < cut (j+1))
    (serve : Bool → R → List R → List R) (insert : Bool → R → List R → List R)
    (hlen : ∀ p x q, (insert p x q).length = q.length + 1)
    (F : List (List R) → V)
    (hs : ∀ xs, F xs ≠ 0 → ∀ x ∈ xs, lo ≤ x.length ∧ x.length ≤ hi)
    (q : List R) (ms : List (Mark R)) :
    let ok := fun (x : List R) => decide (lo ≤ x.length ∧ x.length ≤ hi)
    let f := step (mixed cut idx) serve insert
    let g := step (fun _ => j % 2 == 0) serve insert
    stopped ok f q ms = stopped ok g q ms ∧ F (trace f q ms) = F (trace g q ms) := by
  dsimp only
  let ok := fun (x : List R) => decide (lo ≤ x.length ∧ x.length ≤ hi)
  have agree (n : Nat) (h : lo ≤ n ∧ n ≤ hi) : mixed cut idx n = (j % 2 == 0) := by
    obtain ⟨he,hl,hu⟩ := inside n h.1 h.2
    simp [mixed,he,hl,hu]
  have localStep q m (hq : ok q = true) :
      ok (step (mixed cut idx) serve insert q m) =
        ok (step (fun _ => j % 2 == 0) serve insert q m) ∧
      (ok (step (mixed cut idx) serve insert q m) = true →
        step (mixed cut idx) serve insert q m =
          step (fun _ => j % 2 == 0) serve insert q m) := by
    cases m with
    | tick dt =>
      have eq := agree q.length (of_decide_eq_true hq)
      simp [step,eq]
    | departure i => simp [step]
    | arrival x =>
      constructor
      · simp [step, ok, hlen]
      · intro hx
        have hnext : lo ≤ q.length+1 ∧ q.length+1 ≤ hi := by
          simpa [step, ok, hlen] using hx
        simp [step, agree _ hnext]
  exact ⟨stopped_eq ok _ _ localStep q ms,
    observable_eq ok _ _ localStep F (fun xs hf x hx => decide_eq_true (hs xs hf x hx)) q ms⟩
#print axioms annular_replay
#print axioms stopped_eq
#print axioms observable_eq
end ZwartAnnular
