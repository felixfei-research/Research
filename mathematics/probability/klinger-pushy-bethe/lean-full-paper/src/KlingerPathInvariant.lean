import KlingerPathUsed
import KlingerPhysicalFrontier

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def pathInvariant (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (S : SearchState b k) (U : Finset Address) : Prop :=
  (∀ x∈S.geo.visitedWithRoot, ∃ A, pathUsed r ω x=some A) ∧
  U=S.geo.visited.biUnion (pathSet r ω)

theorem initial_pathInvariant (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    pathInvariant r ω (physicalBlockCommit (initialBlock b k) ω) ∅ := by
  constructor
  · intro x hx
    have hx' : x=[] := by
      simpa [physicalBlockCommit,initialBlock,initialSearchGeometry,SearchGeometry.visitedWithRoot] using hx
    subst x
    exact ⟨∅,pathUsed_nil r ω⟩
  · simp [physicalBlockCommit,initialBlock,initialSearchGeometry]

theorem frontier_parent {S : SearchState b k} (hF : S.geo.exactFrontier)
    {x : Address} (hx : x∈S.geo.frontier) :
    ∃ a j, a∈S.geo.visitedWithRoot ∧ x=a++[j] := by
  have h := (Finset.mem_sdiff.mp (hF ▸ hx)).1
  unfold SearchGeometry.boundaryChildren at h
  rcases Finset.mem_union.mp h with hr|hv
  · obtain ⟨j,hj,he⟩:=childAddress_mem.mp hr
    exact ⟨[],j,Finset.mem_insert_self _ _,he⟩
  · obtain ⟨a,ha,hax⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨j,hj,he⟩:=childAddress_mem.mp hax
    exact ⟨a,j,Finset.mem_insert_of_mem ha,he⟩

theorem pathSet_parent_subset_used {S : SearchState b k} {U : Finset Address}
    {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (h : pathInvariant r ω S U) {a : Address} (ha : a∈S.geo.visitedWithRoot) :
    pathSet r ω a⊆U := by
  rw [h.2]
  intro t ht
  rcases Finset.mem_insert.mp ha with he|ha
  · subst a; rw [pathSet_nil] at ht; exact False.elim (Finset.notMem_empty _ ht)
  · exact Finset.mem_biUnion.mpr ⟨a,ha,ht⟩

theorem used_in_cone_iff_parent {S : SearchState b k} {U : Finset Address}
    {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (h : pathInvariant r ω S U) {x a : Address} {j : ℕ}
    (hx : x∈S.geo.frontier) (ha : a∈S.geo.visitedWithRoot) (hxa : x=a++[j])
    {t : Address} (ht : t∈descBall b x k) : t∈U ↔ t∈pathSet r ω a := by
  constructor
  · intro hU
    rw [h.2] at hU
    obtain ⟨v,hv,hvt⟩:=Finset.mem_biUnion.mp hU
    obtain ⟨V,hV⟩:=h.1 v (Finset.mem_insert_of_mem hv)
    rw [pathSet,hV] at hvt
    obtain ⟨y,hy,hyt,hyp⟩:=pathUsed_token_source r ω hV (by simpa using hvt)
    rcases addressPrefix_comparable (descBall_prefix ht) (descBall_prefix hyt) with hxy|hyx
    · exact False.elim (S.geo.not_below_visited x hx v hv (addressPrefix_trans hxy hy))
    · have hne : y≠x := by
        intro he; subst y
        exact S.geo.not_below_visited x hx v hv hy
      have hya : addressPrefix y a := SearchGeometry.prefix_of_child_simple (hxa ▸ hyx) (hxa ▸ hne)
      obtain ⟨A,hA⟩:=h.1 a ha
      exact pathSet_prefix_subset r ω hya hA hyp
  · exact fun ht=>pathSet_parent_subset_used h ha ht

theorem available_eq_path_parent {S : SearchState b k} {U : Finset Address}
    {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (h : pathInvariant r ω S U) (hi : occupationInvariant ω S U)
    {x a : Address} {j : ℕ} (hx : x∈S.geo.frontier)
    (ha : a∈S.geo.visitedWithRoot) (hxa : x=a++[j]) :
    S.available x=coneAvailable b k ω x (pathSet r ω a) := by
  rw [cone_available_eq ω S U hi hx]
  ext t
  simp only [coneAvailable,Finset.mem_filter]
  by_cases ht : t∈descBall b x k
  · rw [used_in_cone_iff_parent h hx ha hxa ht]
  · simp [ht]

theorem pathInvariant_succeed {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (S : SearchState b k) (U : Finset Address)
    (h : pathInvariant r ω S U) (hi : occupationInvariant ω S U)
    (hF : S.geo.exactFrontier)
    (x : Address) (hx : x∈S.geo.frontier) (hn : (S.available x).Nonempty)
    (B : Finset Address) (hB : B⊆descLayer b x (k+1)) :
    pathInvariant r ω (S.succeed x (r.terminal x (S.available x)) hx
      (r.toPolicy.legal S x hn) B hB) (insert (r.terminal x (S.available x)) U) := by
  obtain ⟨a,j,ha,hxa⟩:=frontier_parent hF hx
  obtain ⟨A,hA⟩:=h.1 a ha
  have he := available_eq_path_parent h hi hx ha hxa
  rw [pathSet,hA] at he
  simp only [Option.getD_some] at he
  have hnew : pathUsed r ω x=some (insert (r.terminal x (S.available x)) A) := by
    classical
    rw [hxa,pathUsed_child,hA]
    unfold pathStep
    simp only [Option.bind_some]
    rw [←hxa,←he,if_pos hn]
  constructor
  · intro y hy
    change y∈insert [] (insert x S.geo.visited) at hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ⟨∅,pathUsed_nil _ _⟩
    · rcases Finset.mem_insert.mp hy with hy|hy
      · rw [hy]; exact ⟨_,hnew⟩
      · exact h.1 y (Finset.mem_insert_of_mem hy)
  · change _=(insert x S.geo.visited).biUnion (pathSet r ω)
    have hsub : A⊆U := by simpa [pathSet,hA] using pathSet_parent_subset_used h ha
    ext t
    simp only [Finset.mem_insert,Finset.mem_biUnion]
    constructor
    · rintro (heq|ht)
      · refine ⟨x,Or.inl rfl,?_⟩
        rw [pathSet,hnew]; simp [heq]
      · rw [h.2] at ht
        obtain ⟨v,hv,hvt⟩:=Finset.mem_biUnion.mp ht
        exact ⟨v,Or.inr hv,hvt⟩
    · rintro ⟨v,heq|hv,hvt⟩
      · subst v
        rw [pathSet,hnew] at hvt
        simp only [Option.getD_some] at hvt
        rcases Finset.mem_insert.mp hvt with heq|hvt
        · exact Or.inl heq
        · exact Or.inr (hsub hvt)
      · exact Or.inr (h.2 ▸ Finset.mem_biUnion.mpr ⟨v,hv,hvt⟩)

#print axioms frontier_parent
#print axioms used_in_cone_iff_parent
#print axioms available_eq_path_parent
#print axioms pathInvariant_succeed
end PushyBethe
