import KlingerRootedAddress

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

structure ActualWalkerState (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) where
  search : SearchState b k
  used : Finset Address
  position : Address
  atVisited : position∈search.geo.visitedWithRoot
  occupied : occupationInvariant ω search used
  paths : pathInvariant r ω search used
  frontier : search.geo.exactFrontier
  prefixClosed : search.geo.prefixClosed
  nonroot : search.geo.NonrootVisited
  rooted : ∀ a∈search.geo.visited, rootedAddress b a

namespace ActualWalkerState

def initial (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) : ActualWalkerState r ω where
  search := physicalBlockCommit (initialBlock b k) ω
  used := ∅
  position := []
  atVisited := Finset.mem_insert_self _ _
  occupied := occupation_initial ω
  paths := initial_pathInvariant r ω
  frontier := SearchGeometry.initial_exactFrontier b k
  prefixClosed := SearchGeometry.initial_prefixClosed b k
  nonroot := VacancyBlock.initial_nonroot b k _ _
  rooted := by simp [physicalBlockCommit,initialBlock,initialSearchGeometry]

variable {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool} (S : ActualWalkerState r ω)

def revisit (x : Address) (hx : x∈S.search.geo.visitedWithRoot) : ActualWalkerState r ω :=
  {S with position:=x, atVisited:=hx}

def enter (x : Address) (hx : x∈S.search.geo.frontier) (hn : (S.search.available x).Nonempty) :
    ActualWalkerState r ω := by
  let t := r.terminal x (S.search.available x)
  let ht := r.toPolicy.legal S.search x hn
  let B := (descLayer b x (k+1)).filter (fun a=>ω (Sum.inl a)=true)
  let hB : B⊆descLayer b x (k+1) := Finset.filter_subset _ _
  refine ⟨S.search.succeed x t hx ht B hB,insert t S.used,x,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact occupation_succeed ω S.search S.used S.occupied x t hx ht
  · exact pathInvariant_succeed S.search S.used S.paths S.occupied S.frontier x hx hn B hB
  · exact S.search.geo.succeed_exactFrontier x hx S.frontier
  · exact S.search.geo.succeed_prefixClosed x hx S.frontier S.prefixClosed
  · exact S.search.geo.succeed_nonroot_visited S.nonroot hx
  · intro a ha
    change a∈insert x S.search.geo.visited at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact frontier_rooted_of_visited S.frontier S.rooted S.nonroot hx
    · exact S.rooted a ha

theorem visited_static {x : Address} (hb : 0<b) (hx : x∈S.search.geo.visitedWithRoot) :
    x∈actualWalkable hb r.toPolicy ω := by
  apply (physical_static_tree_exact hb r ω x).mpr
  refine ⟨?_,S.paths.1 x hx⟩
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact rootedAddress_nil b
  · exact S.rooted x hx

def children (x : Address) : Finset Address :=
  childAddress (if x=[] then b+1 else b) x

theorem child_frontier {a x : Address} (ha : a∈S.search.geo.visitedWithRoot)
    (hx : x∈children (b:=b) a) (hn : x∉S.search.geo.visitedWithRoot) :
    x∈S.search.geo.frontier := by
  rw [S.frontier]
  apply Finset.mem_sdiff.mpr
  refine ⟨?_,fun h=>hn (Finset.mem_insert_of_mem h)⟩
  unfold SearchGeometry.boundaryChildren
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact Finset.mem_union_left _ (by simpa [children,rootFrontier] using hx)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,ha,by simpa [children,S.nonroot a ha] using hx⟩)

theorem unvisited_child_available_iff (hb : 0<b) {a x : Address}
    (ha : a∈S.search.geo.visitedWithRoot) (hx : x∈children (b:=b) a)
    (hn : x∉S.search.geo.visitedWithRoot) :
    (S.search.available x).Nonempty ↔ x∈actualWalkable hb r.toPolicy ω := by
  have hf := S.child_frontier ha hx hn
  obtain ⟨j,hj,hxa⟩ := childAddress_mem.mp hx
  obtain ⟨A,hA⟩ := S.paths.1 a ha
  have he := available_eq_path_parent S.paths S.occupied hf ha hxa
  rw [pathSet,hA] at he
  simp only [Option.getD_some] at he
  constructor
  · intro h
    apply (physical_static_tree_exact hb r ω x).mpr
    refine ⟨frontier_rooted_of_visited S.frontier S.rooted S.nonroot hf,?_⟩
    refine ⟨insert (r.terminal x (S.search.available x)) A,?_⟩
    rw [hxa,pathUsed_child,hA]
    unfold pathStep
    simp only [Option.bind_some]
    rw [←hxa,←he,if_pos h]
  · intro h
    obtain ⟨U,hU⟩ := actualWalkable_path_some hb r ω h
    rw [hxa] at hU
    obtain ⟨A',hA',hh,_⟩ := pathUsed_child_some r ω hU
    rw [hA] at hA'
    have hAA := Option.some.inj hA'
    rw [←hAA,←hxa] at hh
    rw [he]
    exact hh

#print axioms enter
#print axioms visited_static
#print axioms unvisited_child_available_iff
end ActualWalkerState
end PushyBethe
