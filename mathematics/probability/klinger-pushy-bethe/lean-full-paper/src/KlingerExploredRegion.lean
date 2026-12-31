import KlingerFrontier

noncomputable section
namespace PushyBethe

structure SearchGeometry (b k : ℕ) where
  frontier : Finset Address
  visited : Finset Address
  antichain : AddressAntichain frontier
  frontier_nonempty : ∀ x∈frontier, x≠[]
  not_below_visited : ∀ x∈frontier, ∀ v∈visited, ¬addressPrefix x v

namespace SearchGeometry
variable {b k : ℕ} (G : SearchGeometry b k)

def exposed : Finset Address :=
  frontierRegion b k (rootFrontier b) ∪
    G.visited.biUnion (fun x=>descLayer b x (k+1))

theorem fresh_layer_disjoint {x : Address} (hx : x∈G.frontier) :
    Disjoint (descLayer b x (k+1)) G.exposed := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  simp only [exposed,Finset.mem_union,Finset.mem_biUnion,frontierRegion_mem] at hb
  rcases hb with ⟨v,hv,hav⟩|⟨v,hv,hav⟩
  · obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hv
    have h1:=descLayer_length ha
    have h2:=descBall_length_le hav
    have h3 : 0<x.length := List.length_pos_iff.mpr (G.frontier_nonempty x hx)
    simp at h2
    omega
  · have h1 := descLayer_prefix ha
    have h2 := descLayer_prefix hav
    rcases addressPrefix_comparable h1 h2 with h|h
    · exact G.not_below_visited x hx v hv h
    · have he : v≠x := by
        intro he
        subst v
        exact G.not_below_visited x hx x hv (addressPrefix_refl x)
      exact Finset.disjoint_left.mp (descLayer_fresh_vs_ancestor h he) ha hav

def fail (x : Address) : SearchGeometry b k where
  frontier := G.frontier.erase x
  visited := G.visited
  antichain := by
    intro a ha c hc hne
    exact G.antichain a (Finset.mem_erase.mp ha).2 c (Finset.mem_erase.mp hc).2 hne
  frontier_nonempty := fun a ha => G.frontier_nonempty a (Finset.mem_erase.mp ha).2
  not_below_visited := fun a ha v hv => G.not_below_visited a (Finset.mem_erase.mp ha).2 v hv

def succeed (x : Address) (hx : x∈G.frontier) : SearchGeometry b k where
  frontier := expandFrontier b G.frontier x
  visited := insert x G.visited
  antichain := expandFrontier_antichain hx G.antichain
  frontier_nonempty := by
    intro a ha
    simp only [expandFrontier,Finset.mem_union,Finset.mem_erase] at ha
    rcases ha with ⟨hne,ha⟩|ha
    · exact G.frontier_nonempty a ha
    · have hh := childAddress_length ha
      intro he; rw [he] at hh; simp at hh
  not_below_visited := by
    intro a ha v hv hpre
    simp only [expandFrontier,Finset.mem_union,Finset.mem_erase] at ha
    simp only [Finset.mem_insert] at hv
    rcases ha with ⟨hne,ha⟩|ha <;> rcases hv with rfl|hv
    · exact G.antichain a ha v hx hne hpre
    · exact G.not_below_visited a ha v hv hpre
    · have hl := childAddress_length ha
      have hh := addressPrefix_length hpre
      omega
    · exact G.not_below_visited x hx v hv (addressPrefix_trans (childAddress_prefix ha) hpre)

theorem succeed_visited_fresh (x : Address) (hx : x∈G.frontier) : x∉G.visited :=
  fun h=>G.not_below_visited x hx x h (addressPrefix_refl x)

theorem fail_exposed (x : Address) : (G.fail x).exposed=G.exposed := rfl

theorem succeed_exposed (x : Address) (hx : x∈G.frontier) :
    (G.succeed x hx).exposed=G.exposed ∪ descLayer b x (k+1) := by
  ext a
  simp [exposed,succeed,Finset.mem_biUnion,Finset.mem_union,Finset.mem_insert]
  aesop

theorem succeed_exposed_card (x : Address) (hx : x∈G.frontier) :
    (G.succeed x hx).exposed.card=G.exposed.card+b^(k+1) := by
  rw [G.succeed_exposed x hx,Finset.card_union_of_disjoint (G.fresh_layer_disjoint hx).symm,
    descLayer_card]

end SearchGeometry

def initialSearchGeometry (b k : ℕ) : SearchGeometry b k where
  frontier := rootFrontier b
  visited := ∅
  antichain := rootFrontier_antichain b
  frontier_nonempty := by
    intro a ha
    have hh := childAddress_length ha
    intro he
    rw [he] at hh
    simp at hh
  not_below_visited := by simp

theorem initial_exposed (b k : ℕ) :
    (initialSearchGeometry b k).exposed=frontierRegion b k (rootFrontier b) := by
  simp [SearchGeometry.exposed,initialSearchGeometry]

theorem initial_exposed_card (b k : ℕ) :
    (initialSearchGeometry b k).exposed.card=(b+1)*(∑ n∈Finset.range (k+1),b^n) := by
  rw [initial_exposed,root_region_card]

#print axioms SearchGeometry.fresh_layer_disjoint
#print axioms SearchGeometry.succeed
#print axioms SearchGeometry.succeed_exposed_card
#print axioms initial_exposed_card
end PushyBethe
