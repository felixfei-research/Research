import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic

/-!
Deterministic rank-flow and cut-current identities for ordinary one-dimensional
finite-range tagged exclusion. The proofs cover left and right overtaking,
the event-local primitive, its weighted generator divergence, and the centered
rank/current inversion for finite legal occupation histories. They do not
assert a graphical construction on the infinite lattice or a probabilistic
invariance principle.
-/

open scoped BigOperators

noncomputable section

namespace TaggedFiniteRangeRankFlux

private def shiftRightDeparture (k : ℕ) (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨if i.val = 0 then k else i.val - 1, by
    have hi := i.isLt
    split_ifs <;> omega⟩

private def shiftLeftDeparture (k : ℕ) (i : Fin (k + 1)) : Fin (k + 1) :=
  ⟨if i.val = k then 0 else i.val + 1, by
    have hi := i.isLt
    split_ifs <;> omega⟩

private theorem shiftRightDeparture_val (k : ℕ) (i : Fin (k + 1)) :
    (shiftRightDeparture k i).val = if i.val = 0 then k else i.val - 1 := rfl

private theorem shiftLeftDeparture_val (k : ℕ) (i : Fin (k + 1)) :
    (shiftLeftDeparture k i).val = if i.val = k then 0 else i.val + 1 := rfl

/-- The departure at the least rank crosses the other k physical labels. -/
def overtakeRight (k : ℕ) : Equiv.Perm (Fin (k + 1)) where
  toFun := shiftRightDeparture k
  invFun := shiftLeftDeparture k
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change (shiftLeftDeparture k (shiftRightDeparture k i)).val = i.val
    simp only [shiftLeftDeparture_val, shiftRightDeparture_val]
    split_ifs <;> omega
  right_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change (shiftRightDeparture k (shiftLeftDeparture k i)).val = i.val
    simp only [shiftRightDeparture_val, shiftLeftDeparture_val]
    by_cases hr : i.val = k
    · simp only [if_pos hr, if_pos (show (0 : ℕ) = 0 from rfl)] <;> exact hr.symm
    · have hn : i.val + 1 ≠ 0 := by omega
      simp only [if_neg hr, if_neg hn] <;> omega

/-- The departure at the greatest rank crosses the other labels to its left. -/
def overtakeLeft (k : ℕ) : Equiv.Perm (Fin (k + 1)) := (overtakeRight k).symm

theorem overtake_index_values (k : ℕ) (i : Fin (k + 1)) :
    (overtakeRight k i).val = (if i.val = 0 then k else i.val - 1) ∧
    (overtakeLeft k i).val = (if i.val = k then 0 else i.val + 1) := by
  constructor
  · exact shiftRightDeparture_val k i
  · exact shiftLeftDeparture_val k i

/-- Post-update values of 1 + Du at ranks numbered from the left edge. -/
def rankSlope (u : ℕ → ℝ) (i : ℕ) : ℝ := 1 + (u (i + 1) - u i)

def rankPrimitive (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, rankSlope u i

private theorem rankPrimitive_succ (u : ℕ → ℝ) (j : ℕ) :
    rankPrimitive u (j + 1) = rankPrimitive u j + rankSlope u j := by
  simp only [rankPrimitive, Finset.sum_range_succ]

theorem rankPrimitive_closed (u : ℕ → ℝ) (j : ℕ) :
    rankPrimitive u j = (j : ℝ) + u j - u 0 := by
  induction j with
  | zero => simp [rankPrimitive]
  | succ j ih =>
    rw [rankPrimitive_succ, ih]
    simp only [rankSlope, Nat.cast_succ]
    ring

/-- Restricting a primitive difference to a forward rank interval. -/
theorem rankPrimitive_interval (u : ℕ → ℝ) (j width : ℕ) :
    rankPrimitive u (j + width) - rankPrimitive u j =
      ∑ i ∈ Finset.range width, rankSlope u (j + i) := by
  induction width with
  | zero => simp
  | succ width ih =>
    rw [Nat.add_succ, rankPrimitive_succ, Finset.sum_range_succ]
    linarith only [ih]

/-- The signed event contribution C_j, including the actual label permutation. -/
def labelIncrement {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  rankPrimitive u (σ j).val - rankPrimitive u j.val

theorem labelIncrement_forward {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (width : ℕ) (h : (σ j).val = j.val + width) :
    labelIncrement u σ j = ∑ i ∈ Finset.range width, rankSlope u (j.val + i) := by
  unfold labelIncrement
  rw [h]
  exact rankPrimitive_interval u j.val width

theorem labelIncrement_backward {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (width : ℕ) (h : j.val = (σ j).val + width) :
    labelIncrement u σ j = -(∑ i ∈ Finset.range width, rankSlope u ((σ j).val + i)) := by
  calc
    labelIncrement u σ j = -(rankPrimitive u j.val - rankPrimitive u (σ j).val) := by
      unfold labelIncrement
      ring
    _ = _ := by
      rw [h]
      rw [rankPrimitive_interval]

theorem labelIncrement_rank_and_corrector {n : ℕ} (u : ℕ → ℝ)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    labelIncrement u σ j =
      ((σ j).val : ℝ) - (j.val : ℝ) + (u (σ j).val - u j.val) := by
  unfold labelIncrement
  rw [rankPrimitive_closed, rankPrimitive_closed]
  ring

theorem sum_labelIncrement_eq_zero {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ j : Fin n, labelIncrement u σ j) = 0 := by
  unfold labelIncrement
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp σ (fun j : Fin n => rankPrimitive u j.val))

def paddedIncrement {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℝ :=
  if hi : i < n then labelIncrement u σ ⟨i, hi⟩ else 0

def rankPrefix {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, paddedIncrement u σ i

private theorem rankPrefix_succ {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    rankPrefix u σ (j + 1) = rankPrefix u σ j + paddedIncrement u σ j := by
  simp only [rankPrefix, Finset.sum_range_succ]

private theorem rankPrefix_total {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) :
    rankPrefix u σ n = 0 := by
  calc
    rankPrefix u σ n = ∑ i : Fin n, paddedIncrement u σ i.val :=
      Finset.sum_range (n := n) (paddedIncrement u σ)
    _ = ∑ i : Fin n, labelIncrement u σ i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [paddedIncrement, dif_pos i.isLt]
    _ = 0 := sum_labelIncrement_eq_zero u σ

theorem rankPrefix_beyond {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    n ≤ j → rankPrefix u σ j = 0 := by
  induction j with
  | zero =>
    intro _
    simp [rankPrefix]
  | succ j ih =>
    intro h
    by_cases he : j.succ = n
    · exact (congrArg (rankPrefix u σ) he).trans (rankPrefix_total u σ)
    · rw [rankPrefix_succ, ih (by omega)]
      simp [paddedIncrement, show ¬ j < n by omega]

/-- The event contribution at an integer anchor; it is zero off its block. -/
def placedIncrement {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (first j : ℤ) : ℝ :=
  if j < first then 0 else paddedIncrement u σ (j - first).toNat

/-- The cut flux after rank j. With a left edge of first, it includes j. -/
def placedFlux {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (first j : ℤ) : ℝ :=
  rankPrefix u σ (j - first + 1).toNat

theorem placedFlux_divergence {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (first j : ℤ) :
    placedIncrement u σ first j = placedFlux u σ first j - placedFlux u σ first (j - 1) := by
  unfold placedFlux placedIncrement
  have harg : j - 1 - first + 1 = j - first := by omega
  rw [harg]
  by_cases below : j < first
  · have hz : (j - first).toNat = 0 := by omega
    have hzs : (j - first + 1).toNat = 0 := by omega
    simp [below, hz, hzs]
  · have hsucc : (j - first + 1).toNat = (j - first).toNat + 1 := by omega
    rw [if_neg below, hsucc, rankPrefix_succ]
    ring

theorem placedFlux_zero_outside {n : ℕ} (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (first j : ℤ) (hout : j < first ∨ first + (n : ℤ) ≤ j + 1) :
    placedFlux u σ first j = 0 := by
  rcases hout with hlo | hhi
  · have hzero : (j - first + 1).toNat = 0 := by omega
    simp [placedFlux, hzero, rankPrefix]
  · exact rankPrefix_beyond u σ (j - first + 1).toNat (by omega)

/-- One event's finite block, permutation, rate, and post-update observable. -/
structure LocalRankEvent where
  first : ℤ
  length : ℕ
  relabel : Equiv.Perm (Fin length)
  rate : ℝ
  post : ℕ → ℝ

def onEventBlock (e : LocalRankEvent) (j : ℤ) (f : Fin e.length → ℝ) : ℝ :=
  if j < e.first then 0 else
    if hi : (j - e.first).toNat < e.length then f ⟨(j - e.first).toNat, hi⟩ else 0

def eventRankJump (e : LocalRankEvent) (j : ℤ) : ℝ :=
  onEventBlock e j (fun i => ((e.relabel i).val : ℝ) - (i.val : ℝ))

def eventPostCorrection (e : LocalRankEvent) (j : ℤ) : ℝ :=
  onEventBlock e j (fun i => e.post (e.relabel i).val - e.post i.val)

def eventCutFlux (e : LocalRankEvent) (j : ℤ) : ℝ :=
  placedFlux e.post e.relabel e.first j

theorem event_divergence (e : LocalRankEvent) (j : ℤ) :
    eventRankJump e j + eventPostCorrection e j = eventCutFlux e j - eventCutFlux e (j - 1) := by
  unfold eventCutFlux
  rw [← placedFlux_divergence]
  unfold eventRankJump eventPostCorrection onEventBlock placedIncrement paddedIncrement
  by_cases hlo : j < e.first
  · simp [hlo]
  · simp only [if_neg hlo]
    by_cases hi : (j - e.first).toNat < e.length
    · simp only [dif_pos hi]
      exact (labelIncrement_rank_and_corrector e.post e.relabel ⟨(j - e.first).toNat, hi⟩).symm
    · simp [hi]

section Weighted

variable {ι : Type*}

def weightedRankDrift (events : Finset ι) (e : ι → LocalRankEvent) (j : ℤ) : ℝ :=
  ∑ a ∈ events, (e a).rate * eventRankJump (e a) j

def weightedOrderedGenerator (events : Finset ι) (e : ι → LocalRankEvent)
    (ordinaryUpdate : ι → ℝ) : ℝ :=
  ∑ a ∈ events, (e a).rate * ordinaryUpdate a

def weightedTaggedGenerator (events : Finset ι) (e : ι → LocalRankEvent)
    (ordinaryUpdate : ι → ℝ) (j : ℤ) : ℝ :=
  ∑ a ∈ events, (e a).rate * (ordinaryUpdate a + eventPostCorrection (e a) j)

def weightedFlux (events : Finset ι) (e : ι → LocalRankEvent) (j : ℤ) : ℝ :=
  ∑ a ∈ events, (e a).rate * eventCutFlux (e a) j

/-- The manuscript's b + (L - U)u = J_j - J_{j-1} on a finite event family.
The ordinary update is the contribution at the old anchor, common to both
generators; the tagged generator additionally re-roots the actual tag. -/
theorem finite_weighted_rank_flux_identity (events : Finset ι) (e : ι → LocalRankEvent)
    (ordinaryUpdate : ι → ℝ) (j : ℤ) :
    weightedRankDrift events e j +
      (weightedTaggedGenerator events e ordinaryUpdate j -
        weightedOrderedGenerator events e ordinaryUpdate) =
      weightedFlux events e j - weightedFlux events e (j - 1) := by
  unfold weightedRankDrift weightedTaggedGenerator weightedOrderedGenerator weightedFlux
  calc
    _ = ∑ a ∈ events, (e a).rate *
          (eventRankJump (e a) j + eventPostCorrection (e a) j) := by
        simp only [mul_add, Finset.sum_add_distrib]
        ring
    _ = ∑ a ∈ events, (e a).rate * (eventCutFlux (e a) j - eventCutFlux (e a) (j - 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [event_divergence]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib]

end Weighted

/-- A physical cut counts occupied sites weakly to its left. -/
def leftIndicator (x y : ℤ) : ℤ := if y ≤ x then 1 else 0

def cutCount (occupied : Finset ℤ) (x : ℤ) : ℤ :=
  ∑ y ∈ occupied, leftIndicator x y

/-- Remove the physical departure site and insert its vacant destination site. -/
def occupationJump (occupied : Finset ℤ) (a b : ℤ) : Finset ℤ :=
  insert b (occupied.erase a)

/-- The signed rightward current for this one physical jump, independent of re-ranking. -/
def jumpCurrent (x a b : ℤ) : ℤ := leftIndicator x a - leftIndicator x b

theorem jumpCurrent_crossing_sign (x a b : ℤ) :
    jumpCurrent x a b = if a ≤ x ∧ x < b then 1 else if b ≤ x ∧ x < a then -1 else 0 := by
  unfold jumpCurrent leftIndicator
  split_ifs <;> omega

theorem cutCount_jump (occupied : Finset ℤ) (x a b : ℤ)
    (ha : a ∈ occupied) (hb : b ∉ occupied) :
    cutCount (occupationJump occupied a b) x - cutCount occupied x = -jumpCurrent x a b := by
  have hb' : b ∉ occupied.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hout : leftIndicator x a + (∑ y ∈ occupied.erase a, leftIndicator x y) =
      cutCount occupied x := Finset.add_sum_erase occupied (leftIndicator x) ha
  change (∑ y ∈ insert b (occupied.erase a), leftIndicator x y) - cutCount occupied x = _
  rw [Finset.sum_insert hb', ← hout]
  unfold jumpCurrent
  ring

/-- Legal finite physical occupation histories, with the net current at every cut. -/
inductive LegalHistory (initial : Finset ℤ) : Finset ℤ → (ℤ → ℤ) → Prop
  | start : LegalHistory initial initial (fun _ => 0)
  | push {occupied : Finset ℤ} {net : ℤ → ℤ} (prior : LegalHistory initial occupied net)
      (a b : ℤ) (ha : a ∈ occupied) (hb : b ∉ occupied) :
      LegalHistory initial (occupationJump occupied a b) (fun x => net x + jumpCurrent x a b)

theorem finite_cut_conservation {initial occupied : Finset ℤ} {net : ℤ → ℤ}
    (history : LegalHistory initial occupied net) (x : ℤ) :
    cutCount occupied x + net x = cutCount initial x := by
  induction history with
  | start => simp
  | @push priorOccupied priorNet prior a b ha hb ih =>
    change cutCount (occupationJump priorOccupied a b) x + (priorNet x + jumpCurrent x a b) =
      cutCount initial x
    have hj := cutCount_jump priorOccupied x a b ha hb
    omega

/-- Largest rank on the left of a cut, anchored to initial rank zero at the origin. -/
def anchoredRank (initial occupied : Finset ℤ) (x : ℤ) : ℤ :=
  cutCount occupied x - cutCount initial 0

/-- The net right current minus the initial signed count from the origin to the cut. -/
def anchoredCurrent (initial : Finset ℤ) (net : ℤ → ℤ) (x : ℤ) : ℤ :=
  net x - (cutCount initial x - cutCount initial 0)

theorem finite_rank_eq_neg_current {initial occupied : Finset ℤ} {net : ℤ → ℤ}
    (history : LegalHistory initial occupied net) (x : ℤ) :
    anchoredRank initial occupied x = -anchoredCurrent initial net x := by
  have hc := finite_cut_conservation history x
  unfold anchoredRank anchoredCurrent
  omega

/-- The paper's centered height, with the exact sign of the deterministic current. -/
def centeredHeight (initial : Finset ℤ) (net : ℤ → ℤ) (ρ j t : ℝ) (x : ℤ) : ℝ :=
  (anchoredCurrent initial net x : ℝ) - j * t + ρ * (x : ℝ)

/-- At the physical tag's occupied site this gives the exact centered inversion.
It actually holds as a cut identity at every integer x for a legal finite history. -/
theorem finite_centered_rank_height_inversion
    {initial occupied : Finset ℤ} {net : ℤ → ℤ}
    (history : LegalHistory initial occupied net) (ρ j v t : ℝ) (x : ℤ) (hj : j = ρ * v) :
    ρ * ((x : ℝ) - v * t) =
      (anchoredRank initial occupied x : ℝ) + centeredHeight initial net ρ j t x := by
  have hz : (anchoredRank initial occupied x : ℝ) + (anchoredCurrent initial net x : ℝ) = 0 := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (finite_rank_eq_neg_current history x)
    push_cast at hh
    linarith only [hh]
  calc
    ρ * ((x : ℝ) - v * t) = ρ * (x : ℝ) - j * t := by
      rw [hj]
      ring
    _ = _ := by
      unfold centeredHeight
      linarith only [hz]

/-- An ordinary marked particle changes its site only when it is the departure.
When another particle overtakes it, the tag's site is unchanged but its rank may change. -/
inductive MarkedHistory (initial : Finset ℤ) : Finset ℤ → (ℤ → ℤ) → ℤ → Prop
  | start (originOccupied : (0 : ℤ) ∈ initial) :
      MarkedHistory initial initial (fun _ => 0) 0
  | push {occupied : Finset ℤ} {net : ℤ → ℤ} {tag : ℤ}
      (prior : MarkedHistory initial occupied net tag)
      (a b : ℤ) (ha : a ∈ occupied) (hb : b ∉ occupied) :
      MarkedHistory initial (occupationJump occupied a b) (fun x => net x + jumpCurrent x a b)
        (if tag = a then b else tag)

theorem MarkedHistory.forget {initial occupied : Finset ℤ} {net : ℤ → ℤ} {tag : ℤ}
    (h : MarkedHistory initial occupied net tag) :
    LegalHistory initial occupied net ∧ tag ∈ occupied := by
  induction h with
  | start h0 => exact ⟨LegalHistory.start, h0⟩
  | @push priorOccupied priorNet priorTag prior a b ha hb ih =>
    constructor
    · exact LegalHistory.push ih.1 a b ha hb
    · by_cases he : priorTag = a
      · simp [he, occupationJump]
      · rw [if_neg he]
        change priorTag ∈ insert b (priorOccupied.erase a)
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_erase.2 ⟨he, ih.2⟩))

/-- The genuine tagged-site specialization of the two centered current identities. -/
theorem marked_finite_current_and_height
    {initial occupied : Finset ℤ} {net : ℤ → ℤ} {tag : ℤ}
    (h : MarkedHistory initial occupied net tag) (ρ j v t : ℝ) (hj : j = ρ * v) :
    tag ∈ occupied ∧
      anchoredRank initial occupied tag = -anchoredCurrent initial net tag ∧
      ρ * ((tag : ℝ) - v * t) =
        (anchoredRank initial occupied tag : ℝ) + centeredHeight initial net ρ j t tag := by
  obtain ⟨hLegal, hOccupied⟩ := h.forget
  exact ⟨hOccupied, finite_rank_eq_neg_current hLegal tag,
    finite_centered_rank_height_inversion hLegal ρ j v t tag hj⟩

end TaggedFiniteRangeRankFlux

#print axioms TaggedFiniteRangeRankFlux.overtake_index_values
#print axioms TaggedFiniteRangeRankFlux.sum_labelIncrement_eq_zero
#print axioms TaggedFiniteRangeRankFlux.placedFlux_zero_outside
#print axioms TaggedFiniteRangeRankFlux.finite_weighted_rank_flux_identity
#print axioms TaggedFiniteRangeRankFlux.finite_rank_eq_neg_current
#print axioms TaggedFiniteRangeRankFlux.marked_finite_current_and_height
