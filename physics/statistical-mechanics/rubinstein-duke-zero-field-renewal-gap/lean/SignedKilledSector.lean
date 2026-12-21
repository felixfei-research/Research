import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace RubinsteinDuke

abbrev SignedState (ι : Type*) := ι → Option Bool
abbrev MarkWeights (ι : Type*) := Finset ι → Finset ι → ℝ

def signValue : Option Bool → ℝ
  | none => 0
  | some false => -1
  | some true => 1

section FiniteSites
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def occupied (x : SignedState ι) : Finset ι :=
  Finset.univ.filter (fun i => (x i).isSome)

omit [DecidableEq ι] in
@[simp] theorem mem_occupied (x : SignedState ι) (i : ι) :
    i ∈ occupied x ↔ x i ≠ none := by
  cases q : x i <;> simp [occupied, q]

def spinCharacter (x : SignedState ι) (J : Finset ι) : ℝ :=
  ∏ i ∈ J, signValue (x i)

theorem occupied_birth (x : SignedState ι) (i : ι) (b : Bool) :
    occupied (Function.update x i (some b)) = insert i (occupied x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem occupied_death (x : SignedState ι) (i : ι) :
    occupied (Function.update x i none) = (occupied x).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

omit [Fintype ι] in
theorem spinCharacter_unmarked_update (x : SignedState ι) (i : ι)
    (v : Option Bool) (J : Finset ι) (hi : i ∉ J) :
    spinCharacter (Function.update x i v) J = spinCharacter x J := by
  unfold spinCharacter
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hji : j ≠ i := by
    intro he
    subst j
    exact hi hj
  rw [Function.update_of_ne hji]

theorem spinCharacter_marked_update (x : SignedState ι) (i : ι)
    (v : Option Bool) (J : Finset ι) (hi : i ∈ J) :
    spinCharacter (Function.update x i v) J =
      signValue v * spinCharacter x (J.erase i) := by
  calc
    _ = signValue v * spinCharacter (Function.update x i v) (J.erase i) := by
      simpa only [spinCharacter, Function.update_self] using
        (Finset.mul_prod_erase J (fun j => signValue (Function.update x i v j)) hi).symm
    _ = _ := by rw [spinCharacter_unmarked_update x i v _ (Finset.notMem_erase i J)]

omit [Fintype ι] in
theorem spinCharacter_marked_empty (x : SignedState ι) (i : ι)
    (hx : x i = none) (J : Finset ι) (hi : i ∈ J) :
    spinCharacter x J = 0 := by
  simpa only [spinCharacter, hx, signValue, zero_mul] using
    (Finset.mul_prod_erase J (fun j => signValue (x j)) hi).symm

theorem spinCharacter_fair_birth (x : SignedState ι) (i : ι)
    (hx : x i = none) (J : Finset ι) :
    (spinCharacter (Function.update x i (some true)) J +
      spinCharacter (Function.update x i (some false)) J) / 2 = spinCharacter x J := by
  by_cases hi : i ∈ J
  · rw [spinCharacter_marked_update x i _ J hi, spinCharacter_marked_update x i _ J hi,
        spinCharacter_marked_empty x i hx J hi]
    simp only [signValue, one_mul, neg_mul]
    ring
  · rw [spinCharacter_unmarked_update x i _ J hi, spinCharacter_unmarked_update x i _ J hi]
    ring

theorem spinCharacter_death (x : SignedState ι) (i : ι) (J : Finset ι) :
    spinCharacter (Function.update x i none) J =
      if i ∈ J then 0 else spinCharacter x J := by
  by_cases hi : i ∈ J
  · rw [if_pos hi, spinCharacter_marked_update x i _ J hi]
    simp [signValue]
  · rw [if_neg hi, spinCharacter_unmarked_update x i _ J hi]

def transport (e : Equiv.Perm ι) (x : SignedState ι) : SignedState ι :=
  fun i => x (e.symm i)

theorem occupied_transport (e : Equiv.Perm ι) (x : SignedState ι) :
    occupied (transport e x) = (occupied x).map e.toEmbedding := by
  ext j
  constructor
  · intro h
    refine Finset.mem_map.mpr ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simpa [transport] using h
  · intro h
    obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp h
    have he : e i = j := hij
    subst j
    simpa [transport] using hi

omit [Fintype ι] [DecidableEq ι] in
theorem spinCharacter_transport_map (e : Equiv.Perm ι) (x : SignedState ι) (J : Finset ι) :
    spinCharacter (transport e x) (J.map e.toEmbedding) = spinCharacter x J := by
  unfold spinCharacter
  rw [Finset.prod_map]
  simp [transport]

/-- Zero coefficients outside the actual occupied-mark space are automatic
because an unoccupied mark makes the sign character vanish. -/
def walshLift (k : ℕ) (f : MarkWeights ι) (x : SignedState ι) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset ι).powersetCard k, f (occupied x) J * spinCharacter x J

def birthWeights (i : ι) (f : MarkWeights ι) : MarkWeights ι :=
  fun S J => f (insert i S) J

def killedDeathWeights (i : ι) (f : MarkWeights ι) : MarkWeights ι :=
  fun S J => if i ∈ J then 0 else f (S.erase i) J

def transportWeights (e : Equiv.Perm ι) (f : MarkWeights ι) : MarkWeights ι :=
  fun S J => f (S.map e.toEmbedding) (J.map e.toEmbedding)

theorem walsh_fair_birth (k : ℕ) (f : MarkWeights ι)
    (x : SignedState ι) (i : ι) (hx : x i = none) :
    (walshLift k f (Function.update x i (some true)) +
      walshLift k f (Function.update x i (some false))) / 2 =
        walshLift k (birthWeights i f) x := by
  unfold walshLift birthWeights
  rw [occupied_birth, occupied_birth, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [← mul_add, mul_div_assoc, spinCharacter_fair_birth x i hx J]

theorem walsh_killed_death (k : ℕ) (f : MarkWeights ι)
    (x : SignedState ι) (i : ι) :
    walshLift k f (Function.update x i none) = walshLift k (killedDeathWeights i f) x := by
  unfold walshLift killedDeathWeights
  rw [occupied_death]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [spinCharacter_death]
  by_cases h : i ∈ J <;> simp [h]

theorem walsh_transport (k : ℕ) (f : MarkWeights ι)
    (x : SignedState ι) (e : Equiv.Perm ι) :
    walshLift k f (transport e x) = walshLift k (transportWeights e f) x := by
  unfold walshLift transportWeights
  rw [occupied_transport]
  symm
  apply Finset.sum_equiv e.finsetCongr
  · intro J
    simp
  · intro J _
    simp [spinCharacter_transport_map]

omit [DecidableEq ι] in
private theorem walsh_congr_at
    (k : ℕ) (x : SignedState ι) {f g : MarkWeights ι}
    (h : ∀ J, f (occupied x) J = g (occupied x) J) :
    walshLift k f x = walshLift k g x := by
  unfold walshLift
  exact Finset.sum_congr rfl (fun J _ => by rw [h J])

omit [DecidableEq ι] in
private theorem walsh_add (k : ℕ) (f g : MarkWeights ι) (x : SignedState ι) :
    walshLift k (fun S J => f S J + g S J) x = walshLift k f x + walshLift k g x := by
  simp only [walshLift, add_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem walsh_sub (k : ℕ) (f g : MarkWeights ι) (x : SignedState ι) :
    walshLift k (fun S J => f S J - g S J) x = walshLift k f x - walshLift k g x := by
  simp only [walshLift, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
private theorem walsh_mul (k : ℕ) (a : ℝ) (f : MarkWeights ι) (x : SignedState ι) :
    walshLift k (fun S J => a * f S J) x = a * walshLift k f x := by
  simp only [walshLift, mul_assoc, Finset.mul_sum]

omit [DecidableEq ι] in
private theorem walsh_finite_sum {α : Type*} [Fintype α]
    (k : ℕ) (f : α → MarkWeights ι) (x : SignedState ι) :
    walshLift k (fun S J => ∑ i, f i S J) x = ∑ i, walshLift k (f i) x := by
  simp only [walshLift, Finset.sum_mul]
  exact Finset.sum_comm

abbrev activeEdge (i j : ι) (S : Finset ι) : Prop :=
  (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)

/-- Rate-one bulk exchanges only a particle with a vacancy.
In particular two present signs are never exchanged. -/
def signedEdge (i j : ι) (F : SignedState ι → ℝ) (x : SignedState ι) : ℝ :=
  if activeEdge i j (occupied x) then F (transport (Equiv.swap i j) x) - F x else 0

def markedEdge (i j : ι) (f : MarkWeights ι) : MarkWeights ι :=
  fun S J => if activeEdge i j S then
    transportWeights (Equiv.swap i j) f S J - f S J else 0

/-- At an end an occupied link is removed at rate 1. If vacant, each
individual sign is born at rate d, hence the occupancy-birth rate is 2d. -/
def signedEnd (d : ℝ) (i : ι) (F : SignedState ι → ℝ) (x : SignedState ι) : ℝ :=
  if i ∈ occupied x then F (Function.update x i none) - F x
  else d * (F (Function.update x i (some true)) - F x) +
    d * (F (Function.update x i (some false)) - F x)

def markedEnd (d : ℝ) (i : ι) (f : MarkWeights ι) : MarkWeights ι :=
  fun S J => if i ∈ S then killedDeathWeights i f S J - f S J
    else (2 * d) * (birthWeights i f S J - f S J)

theorem walsh_signed_edge (k : ℕ) (f : MarkWeights ι)
    (x : SignedState ι) (i j : ι) :
    signedEdge i j (walshLift k f) x = walshLift k (markedEdge i j f) x := by
  by_cases h : activeEdge i j (occupied x)
  · rw [signedEdge, if_pos h, walsh_transport]
    calc
      _ = walshLift k (fun S J => transportWeights (Equiv.swap i j) f S J - f S J) x :=
        (walsh_sub k _ _ x).symm
      _ = _ := walsh_congr_at k x (fun J => by simp [markedEdge, h])
  · rw [signedEdge, if_neg h]
    symm
    calc
      _ = walshLift k (fun _ _ => 0) x :=
        walsh_congr_at k x (fun J => by simp [markedEdge, h])
      _ = 0 := by simp [walshLift]

theorem walsh_signed_end (k : ℕ) (d : ℝ) (f : MarkWeights ι)
    (x : SignedState ι) (i : ι) :
    signedEnd d i (walshLift k f) x = walshLift k (markedEnd d i f) x := by
  by_cases h : i ∈ occupied x
  · rw [signedEnd, if_pos h, walsh_killed_death]
    calc
      _ = walshLift k (fun S J => killedDeathWeights i f S J - f S J) x :=
        (walsh_sub k _ _ x).symm
      _ = _ := walsh_congr_at k x (fun J => by simp [markedEnd, h])
  · have hi : x i = none := by
      by_contra he
      exact h ((mem_occupied x i).mpr he)
    rw [signedEnd, if_neg h]
    calc
      _ = (2 * d) * ((walshLift k f (Function.update x i (some true)) +
          walshLift k f (Function.update x i (some false))) / 2 - walshLift k f x) := by ring
      _ = (2 * d) * (walshLift k (birthWeights i f) x - walshLift k f x) := by
        rw [walsh_fair_birth k f x i hi]
      _ = walshLift k (fun S J => (2 * d) * (birthWeights i f S J - f S J)) x := by
        rw [walsh_mul, walsh_sub]
      _ = _ := walsh_congr_at k x (fun J => by simp [markedEnd, h])

end FiniteSites

/-- The actual open zero-field signed Rubinstein–Duke chain on n+1 links.
For one link the two reservoir clocks are both correctly counted. -/
def signedGenerator (n : ℕ) (d : ℝ) (F : SignedState (Fin (n + 1)) → ℝ)
    (x : SignedState (Fin (n + 1))) : ℝ :=
  (∑ i : Fin n, signedEdge i.castSucc i.succ F x) +
    signedEnd d 0 F x + signedEnd d (Fin.last n) F x

/-- Killed generator on the actual occupied marks. Removing a marked
particle gives zero incoming value but retains its diagonal term. -/
def markedKilledGenerator (n : ℕ) (d : ℝ) (f : MarkWeights (Fin (n + 1))) :
    MarkWeights (Fin (n + 1)) :=
  fun S J => (∑ i : Fin n, markedEdge i.castSucc i.succ f S J) +
    markedEnd d 0 f S J + markedEnd d (Fin.last n) f S J

/-- Exact microscopic Walsh-sector intertwining, including all reservoir
and killing diagonals. This does not assert any large-n eigenvalue limit. -/
theorem zero_field_signed_generator_intertwines_killed_sector
    (n k : ℕ) (d : ℝ) (f : MarkWeights (Fin (n + 1))) (x : SignedState (Fin (n + 1))) :
    signedGenerator n d (walshLift k f) x = walshLift k (markedKilledGenerator n d f) x := by
  let edgeWeights (i : Fin n) : MarkWeights (Fin (n + 1)) := markedEdge i.castSucc i.succ f
  let bSum : MarkWeights (Fin (n + 1)) := fun S J => ∑ i, edgeWeights i S J
  let eLeft : MarkWeights (Fin (n + 1)) := markedEnd d 0 f
  let eRight : MarkWeights (Fin (n + 1)) := markedEnd d (Fin.last n) f
  let bLeft : MarkWeights (Fin (n + 1)) := fun S J => bSum S J + eLeft S J
  have hWeighted : walshLift k (markedKilledGenerator n d f) x =
      (∑ i, walshLift k (edgeWeights i) x) + walshLift k eLeft x + walshLift k eRight x := by
    calc
      _ = walshLift k (fun S J => bLeft S J + eRight S J) x := rfl
      _ = walshLift k bLeft x + walshLift k eRight x := walsh_add k bLeft eRight x
      _ = (walshLift k bSum x + walshLift k eLeft x) + walshLift k eRight x :=
        congrArg (fun z : ℝ => z + walshLift k eRight x) (walsh_add k bSum eLeft x)
      _ = _ :=
        congrArg (fun z : ℝ => (z + walshLift k eLeft x) + walshLift k eRight x)
          (walsh_finite_sum k edgeWeights x)
  rw [hWeighted]
  simp only [signedGenerator, edgeWeights, eLeft, eRight, walsh_signed_edge, walsh_signed_end]

end RubinsteinDuke

#check RubinsteinDuke.zero_field_signed_generator_intertwines_killed_sector
#print axioms RubinsteinDuke.zero_field_signed_generator_intertwines_killed_sector
