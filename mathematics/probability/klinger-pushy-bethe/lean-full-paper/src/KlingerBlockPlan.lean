import KlingerTokenState

noncomputable section
namespace PushyBethe

structure RoutePolicy (b k : ℕ) where
  select : (S : SearchState b k) → (x : Address) →
    (S.available x).Nonempty → Address
  legal : ∀ (S : SearchState b k) (x : Address) (h : (S.available x).Nonempty), S.LegalVacancy x (select S x h)

def canonicalRoutePolicy (b k : ℕ) : RoutePolicy b k where
  select := fun S x h => Classical.choose (S.legalVacancy_exists h)
  legal := fun S x h => Classical.choose_spec (S.legalVacancy_exists h)

namespace SearchState
variable {b k : ℕ} (S : SearchState b k)

def eligible : Finset Address :=
  S.geo.frontier.filter (fun x => (S.available x).Nonempty)

theorem eligible_nonempty_iff : S.eligible.Nonempty ↔ S.tokens.Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨t,(Finset.mem_inter.mp ht).1⟩
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,hxt⟩:=frontierRegion_mem.mp (S.live ht)
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,⟨t,Finset.mem_inter.mpr ⟨ht,hxt⟩⟩⟩⟩

def eligibleChoice (h : S.tokens.Nonempty) : Address :=
  Classical.choose (Finset.exists_min_image S.eligible List.length (S.eligible_nonempty_iff.mpr h))

theorem eligibleChoice_mem (h : S.tokens.Nonempty) :
    S.eligibleChoice h∈S.eligible :=
  (Classical.choose_spec (Finset.exists_min_image S.eligible List.length (S.eligible_nonempty_iff.mpr h))).1

theorem eligibleChoice_min (h : S.tokens.Nonempty) :
    ∀ x∈S.eligible, (S.eligibleChoice h).length≤x.length :=
  (Classical.choose_spec (Finset.exists_min_image S.eligible List.length (S.eligible_nonempty_iff.mpr h))).2

end SearchState

/-- Immutable fresh block plan. Every bit in this block is sampled before any
future choice; commit uses exactly the accumulated vacant sites. -/
structure VacancyBlock (b k : ℕ) where
  previous : Finset Address
  sites : Finset Address
  fresh : Disjoint previous sites
  positive : sites.Nonempty
  commit : (birth : Finset Address) → birth⊆sites → SearchState b k
  commit_exposed : ∀ birth hb, (commit birth hb).geo.exposed=previous∪sites

def initialBlock (b k : ℕ) : VacancyBlock b k where
  previous := ∅
  sites := frontierRegion b k (rootFrontier b)
  fresh := by simp
  positive := by
    have hh := root_region_card b k
    have hj : 1≤∑ n∈Finset.range (k+1), b^n := by
      calc
        1=b^0 := by simp
        _≤_ := Finset.single_le_sum (fun j hj=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact Finset.card_pos.mp (by rw [hh]; positivity)
  commit := fun birth hb => {
    geo := initialSearchGeometry b k
    tokens := birth
    live := hb
    known := by rw [initial_exposed]; exact Finset.Subset.rfl }
  commit_exposed := by intro birth hb; simp [initial_exposed]

namespace SearchState
variable {b k : ℕ} (S : SearchState b k)

def nextBlock (hb : 0<b) (policy : RoutePolicy b k) (hn : S.tokens.Nonempty) :
    VacancyBlock b k := by
  let x := S.eligibleChoice hn
  have hx := Finset.mem_filter.mp (S.eligibleChoice_mem hn)
  let t := policy.select S x hx.2
  have ht := policy.legal S x hx.2
  exact {
    previous := S.geo.exposed
    sites := descLayer b x (k+1)
    fresh := (S.geo.fresh_layer_disjoint hx.1).symm
    positive := Finset.card_pos.mp (by rw [descLayer_card]; positivity)
    commit := fun birth h => S.succeed x t hx.1 ht birth h
    commit_exposed := by intro birth h; exact S.geo.succeed_exposed x hx.1 }

theorem nextBlock_count (hb : 0<b) (policy : RoutePolicy b k) (hn : S.tokens.Nonempty) :
    (S.nextBlock hb policy hn).sites.card=b^(k+1) := by
  exact descLayer_card _ _ _

theorem nextBlock_tokens (hb : 0<b) (policy : RoutePolicy b k) (hn : S.tokens.Nonempty)
    (birth : Finset Address) (h : birth⊆(S.nextBlock hb policy hn).sites) :
    ((S.nextBlock hb policy hn).commit birth h).tokens.card=S.tokens.card-1+birth.card := by
  let x := S.eligibleChoice hn
  have hx := Finset.mem_filter.mp (S.eligibleChoice_mem hn)
  exact S.succeed_token_count x (policy.select S x hx.2) hx.1 (policy.legal S x hx.2) birth h

theorem nextBlock_visited (hb : 0<b) (policy : RoutePolicy b k) (hn : S.tokens.Nonempty)
    (birth : Finset Address) (h : birth⊆(S.nextBlock hb policy hn).sites) :
    ((S.nextBlock hb policy hn).commit birth h).geo.visited.card=S.geo.visited.card+1 := by
  let x := S.eligibleChoice hn
  have hx := Finset.mem_filter.mp (S.eligibleChoice_mem hn)
  exact S.succeed_visited_count x (policy.select S x hx.2) hx.1 (policy.legal S x hx.2) birth h

end SearchState

#print axioms SearchState.eligible_nonempty_iff
#print axioms SearchState.eligibleChoice_min
#print axioms initialBlock
#print axioms SearchState.nextBlock_count
#print axioms SearchState.nextBlock_tokens
#print axioms SearchState.nextBlock_visited
end PushyBethe
