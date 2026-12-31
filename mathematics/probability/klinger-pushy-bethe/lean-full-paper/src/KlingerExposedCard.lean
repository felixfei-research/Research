import KlingerMachineQueue

noncomputable section
open scoped BigOperators
namespace PushyBethe

theorem descLayers_distinct_disjoint {b n : ℕ} {x y : Address} (h : x≠y) :
    Disjoint (descLayer b x n) (descLayer b y n) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hl1:=descLayer_length ha
  have hl2:=descLayer_length hb
  have hlen : x.length=y.length := by omega
  rcases addressPrefix_comparable (descLayer_prefix ha) (descLayer_prefix hb) with hx|hy
  · exact h (addressPrefix_length_eq hx hlen)
  · exact h (addressPrefix_length_eq hy hlen.symm).symm

theorem root_region_length_le {b k : ℕ} {a : Address}
    (h : a∈frontierRegion b k (rootFrontier b)) : a.length≤k+1 := by
  obtain ⟨v,hv,ha⟩:=frontierRegion_mem.mp h
  have hl:=childAddress_length hv
  have hh:=descBall_length_le ha
  simp at hl
  omega

theorem root_region_disjoint_descLayer {b k : ℕ} {v : Address} (h : v≠[]) :
    Disjoint (frontierRegion b k (rootFrontier b)) (descLayer b v (k+1)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have h1:=root_region_length_le ha
  have h2:=descLayer_length hb
  have h3:=List.length_pos_iff.mpr h
  omega

namespace SearchGeometry
variable {b k : ℕ} (G : SearchGeometry b k)

def NonrootVisited : Prop := ∀ v∈G.visited, v≠[]

theorem exposed_card (h : G.NonrootVisited) :
    G.exposed.card=VacancyMachine.initialCount b k+b^(k+1)*G.visited.card := by
  unfold exposed
  have hd : Disjoint (frontierRegion b k (rootFrontier b))
      (G.visited.biUnion (fun x=>descLayer b x (k+1))) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨v,hv,hav⟩:=Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (root_region_disjoint_descLayer (h v hv)) ha hav
  rw [Finset.card_union_of_disjoint hd,root_region_card,Finset.card_biUnion]
  · simp_rw [descLayer_card]
    simp [VacancyMachine.initialCount,mul_comm]
  · intro a ha c hc hne
    exact descLayers_distinct_disjoint hne

theorem succeed_nonroot_visited (h : G.NonrootVisited) {x : Address} (hx : x∈G.frontier) :
    (G.succeed x hx).NonrootVisited := by
  intro v hv
  change v∈insert x G.visited at hv
  rcases Finset.mem_insert.mp hv with he|hv
  · rw [he]; exact G.frontier_nonempty x hx
  · exact h v hv

end SearchGeometry
namespace VacancyBlock
variable {b k : ℕ}

def NonrootCommit (B : VacancyBlock b k) : Prop :=
  ∀ birth (h : birth⊆B.sites), (B.commit birth h).geo.NonrootVisited

theorem initial_nonroot (b k : ℕ) : (initialBlock b k).NonrootCommit := by
  intro birth h v hv
  simp [initialBlock,initialSearchGeometry] at hv

theorem next_nonroot (S : SearchState b k) (hS : S.geo.NonrootVisited)
    (hb : 0<b) (p : RoutePolicy b k) (hn : S.tokens.Nonempty) :
    (S.nextBlock hb p hn).NonrootCommit := by
  intro birth h
  exact S.geo.succeed_nonroot_visited hS (Finset.mem_filter.mp (S.eligibleChoice_mem hn)).1

end VacancyBlock
namespace VacancyMachine
variable {b k : ℕ}

def nonrootVisited (M : VacancyMachine b k) : Prop :=
  match M with
  | .reading R => R.plan.NonrootCommit
  | .stopped S _ => S.geo.NonrootVisited

theorem start_nonroot (b k : ℕ) : (start b k).nonrootVisited :=
  VacancyBlock.initial_nonroot b k

theorem finish_nonroot (hb : 0<b) (p : RoutePolicy b k) (S : SearchState b k)
    (hS : S.geo.NonrootVisited) : (finish hb p S).nonrootVisited := by
  unfold finish
  split_ifs with h
  · exact VacancyBlock.next_nonroot S hS hb p h
  · exact hS

theorem step_nonroot (hb : 0<b) (p : RoutePolicy b k) (M : VacancyMachine b k)
    (bit : Bool) (h : M.nonrootVisited) : (step hb p M bit).nonrootVisited := by
  cases M with
  | stopped S n => exact h
  | reading R =>
    simp only [step]
    split_ifs
    · exact h
    · apply finish_nonroot
      exact h _ _

theorem fromStream_nonroot (hb : 0<b) (p : RoutePolicy b k) (w : ℕ→Bool) (n : ℕ) :
    (fromStream hb p w n).nonrootVisited := by
  induction n with
  | zero => exact start_nonroot b k
  | succ n ih => exact step_nonroot hb p _ _ ih

end VacancyMachine

#print axioms root_region_disjoint_descLayer
#print axioms SearchGeometry.exposed_card
#print axioms VacancyMachine.fromStream_nonroot
end PushyBethe
