import KlingerPhysicalFrontier

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem physicalSearchRun_geometry (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) :
    let G := (physicalSearchRun hb p ω n).geo
    G.exactFrontier ∧ G.prefixClosed ∧ G.boundedLetters := by
  induction n with
  | zero => exact ⟨SearchGeometry.initial_exactFrontier _ _,SearchGeometry.initial_prefixClosed _ _,SearchGeometry.initial_boundedLetters _ _⟩
  | succ n ih =>
    let S := physicalSearchRun hb p ω n
    by_cases h:S.tokens.Nonempty
    · rw [physicalSearchRun_step hb p ω n h]
      let x:=S.eligibleChoice h
      have hx := (Finset.mem_filter.mp (S.eligibleChoice_mem h)).1
      exact ⟨S.geo.succeed_exactFrontier x hx ih.1,
        S.geo.succeed_prefixClosed x hx ih.1 ih.2.1,
        S.geo.succeed_boundedLetters x hx ih.2.2⟩
    · simpa [physicalSearchRun,h,S] using ih

theorem physicalRun_visited_mono_succ (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) :
    (physicalSearchRun hb p ω n).geo.visited⊆(physicalSearchRun hb p ω (n+1)).geo.visited := by
  let S:=physicalSearchRun hb p ω n
  by_cases h:S.tokens.Nonempty
  · rw [physicalSearchRun_step hb p ω n h]
    change S.geo.visited⊆insert (S.eligibleChoice h) S.geo.visited
    exact Finset.subset_insert _ _
  · simp [physicalSearchRun,h,S]

theorem physicalRun_visited_mono (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    {m n : ℕ} (h:m≤n) :
    (physicalSearchRun hb p ω m).geo.visited⊆(physicalSearchRun hb p ω n).geo.visited := by
  induction n with
  | zero =>
    have he:m=0:=by omega
    rw [he]
  | succ n ih =>
    rcases lt_or_eq_of_le h with hh|rfl
    · exact (ih (by omega)).trans (physicalRun_visited_mono_succ hb p ω n)
    · rfl

theorem physicalRun_success_visited (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h:(physicalSearchRun hb p ω n).tokens.Nonempty) :
    (physicalSearchRun hb p ω (n+1)).geo.visited=
      insert ((physicalSearchRun hb p ω n).eligibleChoice h) (physicalSearchRun hb p ω n).geo.visited := by
  rw [physicalSearchRun_step hb p ω n h]
  rfl

theorem physicalRun_success_card (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h:(physicalSearchRun hb p ω n).tokens.Nonempty) :
    (physicalSearchRun hb p ω (n+1)).geo.visited.card=(physicalSearchRun hb p ω n).geo.visited.card+1 := by
  rw [physicalSearchRun_step hb p ω n h]
  exact SearchState.nextBlock_visited _ _ _ _ _ _

theorem physicalRun_stop_stays (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h:(physicalSearchRun hb p ω n).tokens=∅) :
    physicalSearchRun hb p ω (n+1)=physicalSearchRun hb p ω n := by
  have hh : ¬(physicalSearchRun hb p ω n).tokens.Nonempty := by rw [h]; simp
  simp [physicalSearchRun,hh]

theorem physicalRun_empty_stays (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    {m n : ℕ} (hm:m≤n) (h:(physicalSearchRun hb p ω m).tokens=∅) :
    physicalSearchRun hb p ω n=physicalSearchRun hb p ω m := by
  induction n with
  | zero =>
    have he:m=0:=by omega
    rw [he]
  | succ n ih =>
    rcases lt_or_eq_of_le hm with hn|rfl
    · have he := ih (by omega)
      rw [physicalRun_stop_stays hb p ω n (by rw [he,h]),he]
    · rfl

theorem PhysicalEligible_persists {S : SearchState b k} {x t a : Address}
    (hx : x∈S.geo.frontier) (ht : S.LegalVacancy x t)
    (birth : Finset Address) (hb : birth⊆descLayer b x (k+1))
    (ha : a∈S.eligible) (hne : a≠x) :
    a∈(S.succeed x t hx ht birth hb).eligible := by
  obtain ⟨haf,hat⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,haf⟩)
  · obtain ⟨u,hu⟩:=hat
    obtain ⟨hut,hua⟩:=Finset.mem_inter.mp hu
    have htx : t∈descBall b x k := (Finset.mem_inter.mp ht.1).2
    have hne' : u≠t := by
      intro he;subst u
      exact Finset.disjoint_left.mp (descBall_disjoint
        (S.geo.antichain a haf x hx hne) (S.geo.antichain x hx a haf hne.symm)) hua htx
    exact ⟨u,Finset.mem_inter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_erase.mpr ⟨hne',hut⟩),hua⟩⟩

theorem physicalRun_eligible_persists (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) {a : Address} (ha : a∈(physicalSearchRun hb p ω n).eligible)
    (hne : a∉(physicalSearchRun hb p ω (n+1)).geo.visited) :
    a∈(physicalSearchRun hb p ω (n+1)).eligible := by
  let S:=physicalSearchRun hb p ω n
  have h : S.tokens.Nonempty := S.eligible_nonempty_iff.mp ⟨a,ha⟩
  rw [physicalRun_success_visited hb p ω n h] at hne
  have hh : a≠S.eligibleChoice h := fun he=>hne (Finset.mem_insert.mpr (Or.inl he))
  rw [physicalSearchRun_step hb p ω n h]
  let x:=S.eligibleChoice h
  have hx:=Finset.mem_filter.mp (S.eligibleChoice_mem h)
  exact PhysicalEligible_persists hx.1 (p.legal S x hx.2) _ (Finset.filter_subset _ _) ha hh

#print axioms physicalSearchRun_geometry
#print axioms physicalRun_visited_mono
#print axioms physicalRun_success_card
#print axioms physicalRun_empty_stays
#print axioms physicalRun_eligible_persists
end PushyBethe
