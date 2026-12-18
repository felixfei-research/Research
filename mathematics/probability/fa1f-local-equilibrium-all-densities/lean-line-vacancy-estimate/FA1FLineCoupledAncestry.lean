import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

namespace FA1FLine
abbrev Layout := ℤ → Bool
abbrev Ring := ℤ × Bool

/-- Actual nearest-neighbour FA-1f on the integer line. The ring mark
is the proposed new vacancy value. A ring cannot update its site unless a
neighbour is vacant; it never changes any other site. -/
def refresh (a : Ring) (x : Layout) : Layout := fun j =>
  if j=a.1 ∧ (x (a.1-1) || x (a.1+1)) then a.2 else x j

def run : List Ring → Layout → Layout
  | [], x => x
  | a::l, x => run l (refresh a x)

def mayMove (a : Ring) (i j : ℤ) : Prop :=
  i=j ∨ (j=a.1 ∧ (i=j-1 ∨ i=j+1))

/-- A potential dependency path through a chronologically ordered common
ring tape. A move from one neighbour to the ringing site costs that event;
skipping an event leaves the backward ancestor unchanged. -/
def reaches : List Ring → ℤ → ℤ → Prop
  | [], i, j => i=j
  | a::l, i, j => ∃ k, mayMove a i k ∧ reaches l k j

lemma refresh_equal_of_read_eq (a : Ring) (x y : Layout) (i : ℤ)
    (h0 : x i=y i) (h₁ : i=a.1 → x (i-1)=y (i-1)) (h₂ : i=a.1 → x (i+1)=y (i+1)) :
    refresh a x i=refresh a y i := by
  unfold refresh
  by_cases h : i=a.1
  · have H1 := h₁ h
    have H2 := h₂ h
    simp only [h] at H1 H2 h0 ⊢
    rw [H1,H2,h0]
  · simp [h,h0]

lemma refresh_ne_has_parent (a : Ring) (x y : Layout) (j : ℤ)
    (h : refresh a x j ≠ refresh a y j) :
    ∃ i, x i≠y i ∧ mayMove a i j := by
  by_cases hh : x j=y j
  · by_cases h₁ : j=a.1 → x (j-1)=y (j-1)
    · by_cases h₂ : j=a.1 → x (j+1)=y (j+1)
      · exact (h (refresh_equal_of_read_eq a x y j hh h₁ h₂)).elim
      · push_neg at h₂
        exact ⟨j+1,h₂.2,Or.inr ⟨h₂.1,Or.inr rfl⟩⟩
    · push_neg at h₁
      exact ⟨j-1,h₁.2,Or.inr ⟨h₁.1,Or.inl rfl⟩⟩
  · exact ⟨j,hh,Or.inl rfl⟩

/-- Disagreement after running the same actual line clock word traces to an
initial differing layout site along a chronologically feasible dependency path. -/
theorem coupled_line_disagreement_has_path (l : List Ring) (x y : Layout) (j : ℤ)
    (h : run l x j ≠ run l y j) : ∃ i, x i ≠ y i ∧ reaches l i j := by
  induction l generalizing x y with
  | nil => exact ⟨j,h,rfl⟩
  | cons a l ih =>
    obtain ⟨k,hk,hreach⟩ := ih (refresh a x) (refresh a y) h
    obtain ⟨i,hi,hmove⟩ := refresh_ne_has_parent a x y k hk
    exact ⟨i,hi,k,hmove,hreach⟩

def crosses : List ℤ → ℤ → ℤ → Prop
  | [], i, j => i=j
  | k::s, i, j => (i=k-1 ∨ i=k+1) ∧ crosses s k j

theorem reaches_clock_subsequence (l : List Ring) (i j : ℤ) (h : reaches l i j) :
    ∃ s : List ℤ, s.Sublist (l.map Prod.fst) ∧ crosses s i j := by
  induction l generalizing i with
  | nil =>
    exact ⟨[],List.Sublist.slnil,h⟩
  | cons a l ih =>
    obtain ⟨k,H,hrest⟩ := h
    obtain ⟨s,hs,hw⟩ := ih k hrest
    rcases H with E | ⟨E,hh⟩
    · subst k
      exact ⟨s,hs.cons _,hw⟩
    · subst k
      exact ⟨a.1::s,hs.cons₂ _,⟨hh,hw⟩⟩

lemma crosses_dist_le_length (s : List ℤ) (i j : ℤ) (h : crosses s i j) :
    Int.natAbs (i-j) ≤ s.length := by
  induction s generalizing i with
  | nil =>
    change i=j at h
    subst i
    simp
  | cons k s ih =>
    obtain ⟨H,hrest⟩ := h
    have hD : Int.natAbs (i-k) = 1 := by
      rcases H with H|H <;> rw [H] <;>
        simp [show k - 1 - k = -1 by omega,show k + 1 - k = 1 by omega]
    rw [show i-j=(i-k)+(k-j) by omega]
    exact (Int.natAbs_add_le ..).trans (by rw [hD]; exact by simpa [Nat.add_comm] using Nat.succ_le_succ (ih k hrest))

#print axioms coupled_line_disagreement_has_path
#print axioms reaches_clock_subsequence
#print axioms crosses_dist_le_length
end FA1FLine
