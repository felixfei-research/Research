import KlingerExploredRegion

noncomputable section
namespace PushyBethe

structure SearchState (b k : ℕ) where
  geo : SearchGeometry b k
  tokens : Finset Address
  live : tokens⊆frontierRegion b k geo.frontier
  known : frontierRegion b k geo.frontier⊆geo.exposed

namespace SearchState
variable {b k : ℕ} (S : SearchState b k)

def available (x : Address) : Finset Address := S.tokens ∩ descBall b x k

def LegalVacancy (x t : Address) : Prop :=
  t∈S.available x ∧
    ∀ y : Address, addressPrefix x y → addressPrefix y t → y≠t → y∉S.tokens

theorem legalVacancy_exists {x : Address} (h : (S.available x).Nonempty) :
    ∃ t, S.LegalVacancy x t := by
  classical
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image (S.available x) List.length h
  refine ⟨t,ht,?_⟩
  intro y hxy hyt hne hy
  have ht' := (Finset.mem_inter.mp ht).2
  obtain ⟨w,hw,hb,he⟩ := descBall_mem.mp ht'
  have hyb : y∈descBall b x k := by
    obtain ⟨u,hu⟩:=hxy
    obtain ⟨v,hv⟩:=hyt
    have hh : w=u++v := List.append_cancel_left (by calc
      x++w=t := he.symm
      _=y++v := hv
      _=(x++u)++v := by rw [hu]
      _=x++(u++v) := by simp [List.append_assoc])
    refine descBall_mem.mpr ⟨u,?_,?_,hu⟩
    · rw [hh,List.length_append] at hw; omega
    · intro j hj
      apply hb j
      rw [hh]; exact List.mem_append_left v hj
  have hya : y∈S.available x := Finset.mem_inter.mpr ⟨hy,hyb⟩
  have hh := hmin y hya
  have hyl := addressPrefix_length hyt
  exact hne (addressPrefix_length_eq hyt (by omega))

theorem legalVacancy_root_not_live {x t : Address} (h : S.LegalVacancy x t) (hne : x≠t) :
    x∉S.tokens := h.2 x (addressPrefix_refl x) (descBall_prefix (Finset.mem_inter.mp h.1).2) hne

def fail (x : Address) (hx : x∈S.geo.frontier) (he : S.available x=∅) : SearchState b k where
  geo := S.geo.fail x
  tokens := S.tokens
  live := by
    intro a ha
    have hh := S.live ha
    rw [frontierRegion_erase hx] at hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact hh
    · have hcontr : a∈S.available x := Finset.mem_inter.mpr ⟨ha,hh⟩
      rw [he] at hcontr
      exact False.elim (Finset.notMem_empty _ hcontr)
  known := by
    intro a ha
    apply S.known
    exact (frontierRegion_mem.mpr (by
      obtain ⟨v,hv,hav⟩:=frontierRegion_mem.mp ha
      exact ⟨v,(Finset.mem_erase.mp hv).2,hav⟩))

def succeed (x t : Address) (hx : x∈S.geo.frontier) (ht : S.LegalVacancy x t)
    (birth : Finset Address) (hbirth : birth⊆descLayer b x (k+1)) : SearchState b k where
  geo := S.geo.succeed x hx
  tokens := S.tokens.erase t ∪ birth
  live := by
    intro a ha
    change a∈frontierRegion b k (expandFrontier b S.geo.frontier x)
    rw [frontierRegion_expand_exact hx S.geo.antichain]
    rcases Finset.mem_union.mp ha with he|he
    · apply Finset.mem_union_left
      obtain ⟨hne,hh⟩ := Finset.mem_erase.mp he
      refine Finset.mem_erase.mpr ⟨?_,S.live hh⟩
      intro hEq; subst a
      exact S.legalVacancy_root_not_live ht hne hh
    · exact Finset.mem_union_right _ (hbirth he)
  known := by
    intro a ha
    change a∈(S.geo.succeed x hx).exposed
    rw [S.geo.succeed_exposed]
    change a∈frontierRegion b k (expandFrontier b S.geo.frontier x) at ha
    rw [frontierRegion_expand_exact hx S.geo.antichain] at ha
    rcases Finset.mem_union.mp ha with he|he
    · exact Finset.mem_union_left _ (S.known (Finset.mem_erase.mp he).2)
    · exact Finset.mem_union_right _ he

theorem succeed_token_count (x t : Address) (hx : x∈S.geo.frontier)
    (ht : S.LegalVacancy x t) (birth : Finset Address) (hb : birth⊆descLayer b x (k+1)) :
    (S.succeed x t hx ht birth hb).tokens.card=S.tokens.card-1+birth.card := by
  have hdisj : Disjoint (S.tokens.erase t) birth := by
    apply Finset.disjoint_left.mpr
    intro a ha hba
    have hh := S.known (S.live (Finset.mem_erase.mp ha).2)
    exact Finset.disjoint_left.mp (S.geo.fresh_layer_disjoint hx) (hb hba) hh
  change (S.tokens.erase t ∪ birth).card=_
  rw [Finset.card_union_of_disjoint hdisj,Finset.card_erase_of_mem (Finset.mem_inter.mp ht.1).1]

theorem succeed_visited_count (x t : Address) (hx : x∈S.geo.frontier)
    (ht : S.LegalVacancy x t) (birth : Finset Address) (hb : birth⊆descLayer b x (k+1)) :
    (S.succeed x t hx ht birth hb).geo.visited.card=S.geo.visited.card+1 := by
  change (insert x S.geo.visited).card=_
  rw [Finset.card_insert_of_notMem (S.geo.succeed_visited_fresh x hx)]

end SearchState

def initialSearchState (b k : ℕ) (ω : Address → Bool) : SearchState b k where
  geo := initialSearchGeometry b k
  tokens := (frontierRegion b k (rootFrontier b)).filter (fun a=>ω a=true)
  live := Finset.filter_subset _ _
  known := by rw [initial_exposed]; exact Finset.Subset.rfl

#print axioms SearchState.legalVacancy_exists
#print axioms SearchState.fail
#print axioms SearchState.succeed
#print axioms SearchState.succeed_token_count
#print axioms SearchState.succeed_visited_count
end PushyBethe
