import KlingerReadBlock
import KlingerAdaptiveIid

noncomputable section
namespace PushyBethe

inductive VacancyMachine (b k : ℕ)
  | reading : ReadBlock b k → VacancyMachine b k
  | stopped : SearchState b k → ℕ → VacancyMachine b k

namespace VacancyMachine
variable {b k : ℕ}

def start (b k : ℕ) : VacancyMachine b k :=
  .reading (ReadBlock.start (initialBlock b k))

def next : VacancyMachine b k → Address ⊕ ℕ
  | .reading R => Sum.inl R.nextAddress
  | .stopped _ n => Sum.inr n

def seen : VacancyMachine b k → Set (Address ⊕ ℕ)
  | .reading R => Sum.inl '' (R.actualSeen : Set Address)
  | .stopped S n => (Sum.inl '' (S.geo.exposed : Set Address)) ∪
      (Sum.inr '' {i : ℕ | i<n})

theorem next_not_seen (M : VacancyMachine b k) : M.next∉M.seen := by
  cases M with
  | reading R => simpa [next,seen] using R.next_not_seen
  | stopped S n => simp [next,seen]

def finish (hb : 0<b) (policy : RoutePolicy b k) (S : SearchState b k) : VacancyMachine b k :=
  if h:S.tokens.Nonempty then .reading (ReadBlock.start (S.nextBlock hb policy h))
  else .stopped S 0

theorem finish_seen (hb : 0<b) (policy : RoutePolicy b k) (S : SearchState b k) :
    (finish hb policy S).seen=Sum.inl '' (S.geo.exposed : Set Address) := by
  unfold finish
  split_ifs with h
  · simp only [seen,ReadBlock.start_seen]
    rfl
  · simp [seen]

def step (hb : 0<b) (policy : RoutePolicy b k) : VacancyMachine b k → Bool → VacancyMachine b k
  | .reading R, bit => if h:R.rest.Nonempty then .reading (R.ongoing bit h)
      else finish hb policy (R.completedState bit)
  | .stopped S n, _ => .stopped S (n+1)

theorem seen_step (hb : 0<b) (policy : RoutePolicy b k)
    (M : VacancyMachine b k) (bit : Bool) :
    (step hb policy M bit).seen=insert M.next M.seen := by
  cases M with
  | reading R =>
    simp only [step]
    split_ifs with h
    · simp only [seen,next,R.partial_seen,Finset.coe_insert]
      ext a; simp; aesop
    · have he : R.rest=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [finish_seen,R.completed_seen bit he]
      simp only [seen,next,Finset.coe_insert]
      ext a; simp; aesop
  | stopped S n =>
    ext a
    cases a with
    | inl x => simp [step,seen,next]
    | inr i => simp [step,seen,next]; omega

theorem start_seen_empty (b k : ℕ) : (start b k).seen=∅ := by
  simp [start,seen,ReadBlock.start_seen,initialBlock]

def afterHistory (hb : 0<b) (policy : RoutePolicy b k) (h : List Bool) : VacancyMachine b k :=
  h.foldl (step hb policy) (start b k)

theorem afterHistory_append (hb : 0<b) (policy : RoutePolicy b k) (h : List Bool) (bit : Bool) :
    afterHistory hb policy (h++[bit])=step hb policy (afterHistory hb policy h) bit := by
  simp [afterHistory,List.foldl_append]

theorem afterHistory_seen_mono (hb : 0<b) (policy : RoutePolicy b k)
    (h t : List Bool) :
    (afterHistory hb policy h).seen⊆(afterHistory hb policy (h++t)).seen := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [←List.append_assoc,afterHistory_append,seen_step]
    exact ih.trans (Set.subset_insert _ _)

theorem afterHistory_fresh (hb : 0<b) (policy : RoutePolicy b k)
    (h : List Bool) {i : ℕ} (hi : i<h.length) :
    (afterHistory hb policy (h.take i)).next≠(afterHistory hb policy h).next := by
  let a := h.take i
  let b := h[i]
  let t := h.drop (i+1)
  have he : h=(a++[b])++t := by
    dsimp [a,b,t]
    rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop]
  have h1 : (afterHistory hb policy a).next∈(afterHistory hb policy (a++[b])).seen := by
    rw [afterHistory_append,seen_step]
    exact Set.mem_insert _ _
  have h2 := afterHistory_seen_mono hb policy (a++[b]) t h1
  rw [←he] at h2
  intro hEq
  exact (afterHistory hb policy h).next_not_seen (hEq ▸ h2)

def machineExposure (hb : 0<b) (policy : RoutePolicy b k) : FreshExposure (Address ⊕ ℕ) where
  site h := (afterHistory hb policy h).next
  fresh h i hi := afterHistory_fresh hb policy h hi

theorem machine_adaptive_law (hb : 0<b) (policy : RoutePolicy b k)
    (p : NNReal) (hp : p≤1) :
    (siteVacancyLaw (Address ⊕ ℕ) p hp).map (exposureStream (machineExposure hb policy)) =
      vacancyStreamLaw p hp :=
  exposureStream_iid _ p hp

end VacancyMachine

#print axioms VacancyMachine.seen_step
#print axioms VacancyMachine.afterHistory_fresh
#print axioms VacancyMachine.machineExposure
#print axioms VacancyMachine.machine_adaptive_law
end PushyBethe
