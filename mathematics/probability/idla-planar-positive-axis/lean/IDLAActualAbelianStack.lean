import IDLAActualOuterSelection
open Finset
noncomputable section
namespace IDLAPositiveAxis

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Cumulative arrivals from the actual ordered stack prefix of departure
vertex y to destination x. Preassigned endpoints are not exposed by the
coupling until the corresponding segment is used. -/
def stackIncoming (stack : X→ℕ→X) (y x : X) (k : ℕ) : ℕ :=
    ((Finset.range k).filter fun i => stack y i=x).card

theorem stack_arrivals_monotone (stack : X→ℕ→X) (y x : X) (i j : ℕ)
    (h : i≤j) : stackIncoming stack y x i≤stackIncoming stack y x j := by
  unfold stackIncoming
  apply Finset.card_le_card
  intro a ha
  rw [mem_filter] at ha ⊢
  exact ⟨mem_range.mpr ((mem_range.mp ha.1).trans_le h),ha.2⟩

/-- True lattice toppling configuration, including every already
accounted departure in the stack, independent of the order of exposure. -/
def chipCount (stack : X→ℕ→X) (init u : X→ℕ) (x : X) : ℤ :=
  (init x:ℤ)+(∑ y : X,(stackIncoming stack y x (u y):ℤ))-(u x:ℤ)

/-- The first-excess comparison of Section 3. If the competing stable
toppling vector has no smaller prefix counts, and the same count at x,
its incoming contributions dominate those of the first vector. -/
theorem chip_count_before_excess (stack : X→ℕ→X) (init u v : X→ℕ) (x : X)
    (huv : ∀ y, u y≤v y) (hx : u x=v x) :
    chipCount stack init u x≤chipCount stack init v x := by
  unfold chipCount
  have hs : (∑ y : X,(stackIncoming stack y x (u y):ℤ))≤
      ∑ y : X,(stackIncoming stack y x (v y):ℤ) := by
    apply Finset.sum_le_sum
    intro y _
    exact_mod_cast stack_arrivals_monotone stack y x (u y) (v y) (huv y)
  rw [hx]
  linarith

/-- Legality of an actually active departure, even if unused/paused
chips and in-transit endpoint arrivals are accounted only in the
abstract configuration. The invariant itself is a coupling input. -/
theorem held_chip_active_departure_legal (stack : X→ℕ→X) (init u active inactive held : X→ℕ)
    (x : X) (hAccounting : chipCount stack init u x=(active x:ℤ)+inactive x+held x)
    (hactive : 2≤active x) : 2≤chipCount stack init u x := by
  rw [hAccounting]
  exact_mod_cast (show 2≤active x+inactive x+held x by omega)

def legalStep (stack : X→ℕ→X) (init u v : X→ℕ) : Prop :=
    ∃ x, 2≤chipCount stack init u x ∧ ∀ y, v y=u y+if y=x then 1 else 0

def stable (stack : X→ℕ→X) (init u : X→ℕ) : Prop :=
    ∀ x, chipCount stack init u x≤1

/-- Every legal finite prefix of the actual exposure order is dominated
in toppling counts by any stable final execution. This proves that
there can be no first departure exceeding the other's final count. -/
theorem actual_least_action (stack : X→ℕ→X) (init : X→ℕ)
    (T : ℕ→X→ℕ) (v : X→ℕ) (N : ℕ)
    (hStart : ∀ x, T 0 x=0)
    (hStep : ∀ k<N, legalStep stack init (T k) (T (k+1)))
    (hStable : stable stack init v) :
    ∀ k≤N, ∀ x, T k x≤v x := by
  intro k
  induction k with
  | zero =>
    intro _ x
    rw [hStart x]
    exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk' : k<N := by omega
    have hp := ih hk'.le
    obtain ⟨x,hlegal,hstep⟩ := hStep k hk'
    have hx : T k x<v x := by
      by_contra! hh
      have heq : T k x=v x := le_antisymm (hp x) hh
      have hc := chip_count_before_excess stack init (T k) v x hp heq
      have hs := hStable x
      omega
    intro y
    rw [hstep y]
    by_cases he : y=x
    · subst y
      simp
      omega
    · simpa [he] using hp y

/-- Two stable finite executions on the same exact full stacks have equal
toppling counts and final occupied configurations. This is the discrete
abelian part of the killed-then-resumed coupling; finite termination
and legal exposure of Brownian grid segments remain separate inputs. -/
theorem actual_same_final_stack_configuration (stack : X→ℕ→X) (init : X→ℕ)
    (T S : ℕ→X→ℕ) (N M : ℕ)
    (hT0 : ∀ x,T 0 x=0) (hS0 : ∀ x,S 0 x=0)
    (hT : ∀ k<N,legalStep stack init (T k) (T (k+1)))
    (hS : ∀ k<M,legalStep stack init (S k) (S (k+1)))
    (hTN : stable stack init (T N)) (hSM : stable stack init (S M)) :
    T N=S M ∧ (∀ x,chipCount stack init (T N) x=chipCount stack init (S M) x) := by
  have h1 := actual_least_action stack init T (S M) N hT0 hT hSM N le_rfl
  have h2 := actual_least_action stack init S (T N) M hS0 hS hTN M le_rfl
  have heq : T N=S M := funext (fun x => le_antisymm (h1 x) (h2 x))
  exact ⟨heq,by rw [heq]; intro x; rfl⟩

#print axioms stack_arrivals_monotone
#print axioms chip_count_before_excess
#print axioms held_chip_active_departure_legal
#print axioms actual_least_action
#print axioms actual_same_final_stack_configuration
end IDLAPositiveAxis

