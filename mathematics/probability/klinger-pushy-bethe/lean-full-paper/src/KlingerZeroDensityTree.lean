import KlingerOriginalEndpoints
noncomputable section
open Set MeasureTheory Classical Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ}

theorem allVacant_path (r : LocalRoute b k) (ω : SiteField)
    (hω:∀ x : Address,ω (Sum.inl x)=true) (a : Address) :
    ∃ U,pathUsed r ω a=some U ∧ ∀ x∈U,x.length≤a.length := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨∅,pathUsed_nil r ω,by simp⟩
  | append_singleton a j ih =>
    obtain ⟨U,hU,hbound⟩:=ih
    let x:=a++[j]
    let A:=coneAvailable b k ω x U
    have hx : x∈A := by
      apply Finset.mem_filter.mpr
      refine ⟨descBall_mem.mpr ⟨[],by simp,by simp,by simp⟩,hω x,?_⟩
      intro hx
      have hh:=hbound x hx
      simp [x] at hh
    have hA:A.Nonempty:=⟨x,hx⟩
    have hsub:A⊆descBall b x k:=Finset.filter_subset _ _
    have ht:=r.legal x A hA hsub
    have he:r.terminal x A=x := by
      by_contra hn
      exact ht.2 x (addressPrefix_refl _) (descBall_prefix (hsub ht.1)) (Ne.symm hn) hx
    refine ⟨insert x U,?_,?_⟩
    · rw [pathUsed_child,hU]
      change (if A.Nonempty then some (insert (r.terminal x A) U) else none)=_
      rw [if_pos hA,he]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rfl
      · have hh:=hbound y hy; simp; omega

theorem allVacant_actualWalkable (hb : 0<b) (r : LocalRoute b k) (ω : SiteField)
    (hω:∀ x : Address,ω (Sum.inl x)=true) :
    actualWalkable hb r.toPolicy ω={a | rootedAddress b a} := by
  ext a
  constructor
  · exact fun h=>((physical_static_tree_exact hb r ω a).mp h).1
  · intro ha
    obtain ⟨U,hU,_⟩:=allVacant_path r ω hω a
    exact path_some_actualWalkable hb r ω ha hU

theorem allVacant_full_neighbors (hb : 0<b) (r : LocalRoute b k) (ω : SiteField)
    (hω:∀ x : Address,ω (Sum.inl x)=true) {a : Address} (ha:rootedAddress b a) :
    feasibleNeighbors b (actualWalkable hb r.toPolicy ω) a=treeNeighbors b a := by
  rw [allVacant_actualWalkable hb r ω hω]
  apply Finset.filter_eq_self.mpr
  intro y hy
  unfold treeNeighbors at hy
  split_ifs at hy with h
  · obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp (show y∈childAddress _ a from hy)
    exact rootedAddress_child ha hj
  · rcases Finset.mem_insert.mp hy with rfl|hy
    · exact rootedAddress_prefix ha (parent_prefix a)
    · obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp (show y∈childAddress _ a from hy)
      exact rootedAddress_child ha hj

theorem allVacant_uniform_step (hb : 0<b) (r : LocalRoute b k) (ω : SiteField)
    (hω:∀ x : Address,ω (Sum.inl x)=true) (c : WalkConvention) {a y : Address}
    (ha:rootedAddress b a) (hy:y∈treeNeighbors b a) :
    uniformFiniteLaw (WalkerSeed b) {u | walkNext b (actualWalkable hb r.toPolicy ω) c a u=y}=
      ((b+1:ℕ):ℝ≥0∞)⁻¹ := by
  have he:=allVacant_full_neighbors hb r ω hω ha
  have hn : y≠a := by
    intro h; subst y
    unfold treeNeighbors at hy
    split_ifs at hy with h
    · have hh:=childAddress_length (show a∈childAddress _ a from hy); omega
    · rcases Finset.mem_insert.mp hy with hh|hh
      · have hl:=parent_length h; rw [←hh] at hl; omega
      · have hl:=childAddress_length (show a∈childAddress _ a from hh); omega
  rw [walkNext_transition b _ c a y (he.symm ▸ hy) hn]
  have hF:proposalSet b (actualWalkable hb r.toPolicy ω) c a=treeNeighbors b a := by
    cases c with
    | attempted => rfl
    | feasible =>
      have hN : (treeNeighbors b a).Nonempty := Finset.card_pos.mp (by simp [treeNeighbors_card])
      simp [proposalSet,he,hN]
  rw [hF,treeNeighbors_card]

#print axioms allVacant_actualWalkable
#print axioms allVacant_uniform_step
end PushyBethe
