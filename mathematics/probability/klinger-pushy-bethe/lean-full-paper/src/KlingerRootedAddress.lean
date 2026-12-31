import KlingerStaticWalkable

noncomputable section
namespace PushyBethe

theorem rootedAddress_nil (b : ℕ) : rootedAddress b [] := by
  intro a j w h
  have he:=congrArg List.length h
  simp at he; omega

theorem rootedAddress_child {b : ℕ} {a : Address} {j : ℕ}
    (ha : rootedAddress b a) (hj : j<(if a=[] then b+1 else b)) :
    rootedAddress b (a++[j]) := by
  intro p i w h
  have hpre : addressPrefix (p++[i]) (a++[j]) := ⟨w,h⟩
  by_cases he : p++[i]=a++[j]
  · have hp : p=a := by
      have hh:=congrArg List.length he
      simp only [List.length_append,List.length_singleton] at hh
      have hl : p.length=a.length := by omega
      have q:=congrArg (List.take p.length) he
      simpa [hl] using q
    subst p
    have hi : i=j := by simpa using List.append_cancel_left he
    simpa [hi] using hj
  · have hp := SearchGeometry.prefix_of_child_simple hpre he
    obtain ⟨v,hv⟩:=hp
    exact ha p i v hv

variable {b k : ℕ}

theorem frontier_rooted_of_visited {S : SearchState b k} (hF : S.geo.exactFrontier)
    (hv : ∀ a∈S.geo.visited, rootedAddress b a)
    (hn : S.geo.NonrootVisited) {x : Address} (hx : x∈S.geo.frontier) :
    rootedAddress b x := by
  rw [hF] at hx
  have h := (Finset.mem_sdiff.mp hx).1
  unfold SearchGeometry.boundaryChildren at h
  rcases Finset.mem_union.mp h with hr|hunion
  · obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hr
    exact rootedAddress_child (rootedAddress_nil b) (by simpa using hj)
  · obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hunion
    obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hx
    exact rootedAddress_child (hv a ha) (by simpa [hn a ha] using hj)

theorem physicalRun_rooted (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) : ∀ a∈(physicalSearchRun hb r.toPolicy ω n).geo.visited, rootedAddress b a := by
  induction n with
  | zero => simp [physicalSearchRun,physicalBlockCommit,initialBlock,initialSearchGeometry]
  | succ n ih =>
    let S:=physicalSearchRun hb r.toPolicy ω n
    by_cases h:S.tokens.Nonempty
    · rw [physicalRun_success_visited hb r.toPolicy ω n h]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact frontier_rooted_of_visited (physicalSearchRun_geometry hb r.toPolicy ω n).1 ih
          (physicalRun_nonroot hb r ω n) (Finset.mem_filter.mp (S.eligibleChoice_mem h)).1
      · exact ih a ha
    · simpa [physicalSearchRun,h,S] using ih

theorem physical_static_tree_exact (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (x : Address) : x∈actualWalkable hb r.toPolicy ω ↔ rootedAddress b x ∧
      ∃ U, pathUsed r ω x=some U := by
  constructor
  · intro h
    refine ⟨?_,actualWalkable_path_some hb r ω h⟩
    obtain ⟨n,hn⟩:=h
    rcases Finset.mem_insert.mp hn with rfl|hn
    · exact rootedAddress_nil b
    · exact physicalRun_rooted hb r ω n x hn
  · rintro ⟨hr,U,hU⟩
    exact path_some_actualWalkable hb r ω hr hU

#print axioms rootedAddress_child
#print axioms physical_static_tree_exact
end PushyBethe
