import KlingerExposureMachine

noncomputable section
namespace PushyBethe
namespace VacancyBlock
variable {b k : ℕ}

def baseTokens (B : VacancyBlock b k) : ℕ :=
  (B.commit ∅ (Finset.empty_subset _)).tokens.card

def LinearTokens (B : VacancyBlock b k) : Prop :=
  ∀ (birth : Finset Address) (h : birth⊆B.sites),
    (B.commit birth h).tokens.card=B.baseTokens+birth.card

theorem initial_linear (b k : ℕ) : (initialBlock b k).LinearTokens := by
  intro birth h
  simp [initialBlock,baseTokens]

theorem initial_base (b k : ℕ) : (initialBlock b k).baseTokens=0 := by
  simp [initialBlock,baseTokens]

theorem next_base (S : SearchState b k) (hb : 0<b) (p : RoutePolicy b k)
    (hn : S.tokens.Nonempty) :
    (S.nextBlock hb p hn).baseTokens=S.tokens.card-1 := by
  unfold baseTokens
  rw [S.nextBlock_tokens]
  simp

theorem next_linear (S : SearchState b k) (hb : 0<b) (p : RoutePolicy b k)
    (hn : S.tokens.Nonempty) : (S.nextBlock hb p hn).LinearTokens := by
  intro birth h
  rw [S.nextBlock_tokens,next_base]

end VacancyBlock

namespace VacancyMachine
variable {b k : ℕ}

def live (M : VacancyMachine b k) : Prop :=
  match M with | .reading _ => True | .stopped _ _ => False

def wellFormed (M : VacancyMachine b k) : Prop :=
  match M with
  | .reading R => R.plan.LinearTokens
  | .stopped S _ => S.tokens=∅

def potential (M : VacancyMachine b k) : ℕ :=
  match M with
  | .reading R => R.remaining.card+b^(k+1)*(R.plan.baseTokens+R.births.card)
  | .stopped _ _ => 0

theorem initial_wellFormed (b k : ℕ) : (start b k).wellFormed :=
  VacancyBlock.initial_linear b k

theorem initial_potential (b k : ℕ) :
    (start b k).potential=(b+1)*(∑ n∈Finset.range (k+1),b^n) := by
  change (frontierRegion b k (rootFrontier b)).card+b^(k+1)*((initialBlock b k).baseTokens+0)=_
  rw [VacancyBlock.initial_base,root_region_card]
  simp

theorem live_iff_potential_pos (M : VacancyMachine b k) : M.live ↔ 0<M.potential := by
  cases M with
  | reading R =>
    have h := Finset.card_pos.mpr R.pending
    simp only [live,potential,true_iff]
    exact lt_of_lt_of_le h (Nat.le_add_right _ _)
  | stopped S n => simp [live,potential]

theorem finish_wellFormed (hb : 0<b) (p : RoutePolicy b k) (S : SearchState b k) :
    (finish hb p S).wellFormed := by
  unfold finish
  split_ifs with h
  · exact VacancyBlock.next_linear S hb p h
  · exact Finset.not_nonempty_iff_eq_empty.mp h

theorem finish_potential (hb : 0<b) (p : RoutePolicy b k) (S : SearchState b k) :
    (finish hb p S).potential=b^(k+1)*S.tokens.card := by
  unfold finish
  split_ifs with h
  · have hc : 0<S.tokens.card := Finset.card_pos.mpr h
    simp only [potential,ReadBlock.start,Finset.card_empty,add_zero,S.nextBlock_count,VacancyBlock.next_base]
    calc
      _=b^(k+1)*(S.tokens.card-1+1) := by ring
      _=_ := by congr 1; omega
  · have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simp [potential,hz]

theorem step_wellFormed (hb : 0<b) (p : RoutePolicy b k) (M : VacancyMachine b k)
    (bit : Bool) (h : M.wellFormed) : (step hb p M bit).wellFormed := by
  cases M with
  | reading R =>
    simp only [step]
    split_ifs
    · exact h
    · exact finish_wellFormed hb p _
  | stopped S n => exact h

theorem step_potential_live (hb : 0<b) (p : RoutePolicy b k) (M : VacancyMachine b k)
    (bit : Bool) (h : M.wellFormed) (hl : M.live) :
    (step hb p M bit).potential=M.potential-1+b^(k+1)*(if bit then 1 else 0) := by
  cases M with
  | stopped S n => exact False.elim hl
  | reading R =>
    have hpos : 0<R.remaining.card := Finset.card_pos.mpr R.pending
    simp only [step]
    by_cases hrest : R.rest.Nonempty
    · rw [dif_pos hrest]
      change R.rest.card+b^(k+1)*(R.plan.baseTokens+(R.updatedBirths bit).card)=_
      rw [R.rest_card,R.updated_births_card]
      change _=R.remaining.card+b^(k+1)*(R.plan.baseTokens+R.births.card)-1+_
      simp only [Nat.mul_add]
      omega
    · rw [dif_neg hrest]
      have hzero := Finset.not_nonempty_iff_eq_empty.mp hrest
      have hrc := R.rest_card
      rw [hzero,Finset.card_empty] at hrc
      have hone : R.remaining.card=1 := by omega
      rw [finish_potential]
      change R.plan.LinearTokens at h
      have hc := h (R.updatedBirths bit) (R.updatedBirths_sites bit)
      change (R.completedState bit).tokens.card=_ at hc
      rw [hc,R.updated_births_card]
      change _=R.remaining.card+b^(k+1)*(R.plan.baseTokens+R.births.card)-1+_
      rw [hone]
      simp only [Nat.mul_add]
      omega

theorem step_stopped (hb : 0<b) (p : RoutePolicy b k) (M : VacancyMachine b k)
    (bit : Bool) (h : ¬M.live) : ¬(step hb p M bit).live := by
  cases M with
  | stopped S n => simp [step,live]
  | reading R => exact False.elim (h trivial)

end VacancyMachine

#print axioms VacancyBlock.next_linear
#print axioms VacancyMachine.initial_potential
#print axioms VacancyMachine.finish_potential
#print axioms VacancyMachine.step_wellFormed
#print axioms VacancyMachine.step_potential_live
end PushyBethe
