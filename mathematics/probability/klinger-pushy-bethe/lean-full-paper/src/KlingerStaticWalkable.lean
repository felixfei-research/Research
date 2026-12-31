import KlingerPathInvariant
import KlingerBreadthComplete
import KlingerExposedCard

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem physicalRun_pathInvariant (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) : pathInvariant r ω (physicalSearchRun hb r.toPolicy ω n)
      (physicalConsumed hb r.toPolicy ω n) := by
  induction n with
  | zero => exact initial_pathInvariant r ω
  | succ n ih =>
    let S := physicalSearchRun hb r.toPolicy ω n
    by_cases h:S.tokens.Nonempty
    · rw [physicalSearchRun_step hb r.toPolicy ω n h]
      simp only [physicalConsumed]
      change pathInvariant r ω _ (if hn:S.tokens.Nonempty then _ else _)
      rw [dif_pos h]
      let x := S.eligibleChoice h
      have hx := Finset.mem_filter.mp (S.eligibleChoice_mem h)
      exact pathInvariant_succeed S _ ih (physicalRun_occupation hb r.toPolicy ω n)
        (physicalSearchRun_geometry hb r.toPolicy ω n).1 x hx.1 hx.2 _ (Finset.filter_subset _ _)
    · simp [physicalSearchRun,physicalConsumed,h,S]
      exact ih

def rootedAddress (b : ℕ) (x : Address) : Prop :=
  ∀ a j w, x=a++[j]++w → j<(if a=[] then b+1 else b)

theorem rootedAddress_prefix {b : ℕ} {x a : Address} (hx : rootedAddress b x)
    (ha : addressPrefix a x) : rootedAddress b a := by
  obtain ⟨w,rfl⟩:=ha
  intro p j u he
  apply hx p j (u++w)
  rw [he,List.append_assoc]

theorem actualWalkable_path_some (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {x : Address} (hx : x∈actualWalkable hb r.toPolicy ω) :
    ∃ U,pathUsed r ω x=some U := by
  obtain ⟨n,hn⟩:=hx
  exact (physicalRun_pathInvariant hb r ω n).1 x hn

theorem physicalRun_nonroot (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) : (physicalSearchRun hb r.toPolicy ω n).geo.NonrootVisited := by
  induction n with
  | zero => exact VacancyBlock.initial_nonroot b k _ _
  | succ n ih =>
    let S := physicalSearchRun hb r.toPolicy ω n
    by_cases h:S.tokens.Nonempty
    · rw [physicalSearchRun_step hb r.toPolicy ω n h]
      exact VacancyBlock.next_nonroot S ih hb r.toPolicy h _ _
    · simpa [physicalSearchRun,h,S] using ih

theorem path_some_actualWalkable (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {x : Address} (hx : rootedAddress b x) {U : Finset Address}
    (h : pathUsed r ω x=some U) : x∈actualWalkable hb r.toPolicy ω := by
  induction x using List.reverseRecOn generalizing U with
  | nil => exact ⟨0,Finset.mem_insert_self _ _⟩
  | append_singleton a j ih =>
    obtain ⟨A,hA,hn,_⟩ := pathUsed_child_some r ω h
    obtain ⟨n,ha⟩ := ih (rootedAddress_prefix hx ⟨[j],rfl⟩) hA
    let S := physicalSearchRun hb r.toPolicy ω n
    by_cases hv : a++[j]∈S.geo.visited
    · exact ⟨n,Finset.mem_insert_of_mem hv⟩
    have hF := (physicalSearchRun_geometry hb r.toPolicy ω n).1
    have hj := hx a j [] (by simp)
    have hfront : a++[j]∈S.geo.frontier := by
      rw [hF]
      apply Finset.mem_sdiff.mpr
      refine ⟨?_,hv⟩
      unfold SearchGeometry.boundaryChildren
      rcases Finset.mem_insert.mp ha with he|ha
      · subst a
        apply Finset.mem_union_left
        exact childAddress_mem.mpr ⟨j,by simpa using hj,rfl⟩
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨a,ha,childAddress_mem.mpr ⟨j,?_,rfl⟩⟩
        have hne : a≠[] := by
          intro he
          subst a
          exact physicalRun_nonroot hb r ω n [] ha rfl
        simpa [hne] using hj
    have he := available_eq_path_parent (physicalRun_pathInvariant hb r ω n)
      (physicalRun_occupation hb r.toPolicy ω n) hfront ha rfl
    rw [pathSet,hA] at he
    exact actualWalkable_of_eligible hb r.toPolicy ω n
      (Finset.mem_filter.mpr ⟨hfront,by rw [he]; exact hn⟩)

#print axioms physicalRun_pathInvariant
#print axioms actualWalkable_path_some
#print axioms path_some_actualWalkable
end PushyBethe
