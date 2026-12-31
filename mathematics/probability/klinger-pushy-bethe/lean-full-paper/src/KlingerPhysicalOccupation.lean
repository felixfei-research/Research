import KlingerPhysicalRange

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def physicalConsumed (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool) :
    ℕ → Finset Address
  | 0 => ∅
  | n+1 =>
    let S := physicalSearchRun hb p ω n
    if hn:S.tokens.Nonempty then
      let x := S.eligibleChoice hn
      let hx := Finset.mem_filter.mp (S.eligibleChoice_mem hn)
      insert (p.select S x hx.2) (physicalConsumed hb p ω n)
    else physicalConsumed hb p ω n

def occupationInvariant (ω : Address ⊕ ℕ→Bool) (S : SearchState b k)
    (used : Finset Address) : Prop :=
  used⊆S.geo.exposed ∧
  S.tokens=(frontierRegion b k S.geo.frontier).filter
    (fun a=>ω (Sum.inl a)=true ∧ a∉used)

theorem occupation_initial (ω : Address ⊕ ℕ→Bool) :
    occupationInvariant ω (physicalBlockCommit (initialBlock b k) ω) ∅ := by
  simp [occupationInvariant,physicalBlockCommit,initialBlock,initialSearchGeometry]

theorem occupation_succeed (ω : Address ⊕ ℕ→Bool) (S : SearchState b k)
    (used : Finset Address) (h : occupationInvariant ω S used)
    (x t : Address) (hx : x∈S.geo.frontier) (ht : S.LegalVacancy x t) :
    occupationInvariant ω (S.succeed x t hx ht ((descLayer b x (k+1)).filter
      (fun a=>ω (Sum.inl a)=true)) (Finset.filter_subset _ _)) (insert t used) := by
  obtain ⟨hused,htok⟩ := h
  have ht_old : t∈S.tokens := (Finset.mem_inter.mp ht.1).1
  have ht_exposed := S.known (S.live ht_old)
  have htNot : t∉used := by
    rw [htok] at ht_old
    exact (Finset.mem_filter.mp ht_old).2.2
  constructor
  · intro a ha
    change a∈(S.geo.succeed x hx).exposed
    rw [S.geo.succeed_exposed]
    rcases Finset.mem_insert.mp ha with he|ha
    · rw [he]; exact Finset.mem_union_left _ ht_exposed
    · exact Finset.mem_union_left _ (hused ha)
  · change S.tokens.erase t ∪ (descLayer b x (k+1)).filter (fun a=>ω (Sum.inl a)=true) =
      (frontierRegion b k (expandFrontier b S.geo.frontier x)).filter _
    rw [frontierRegion_expand_exact hx S.geo.antichain]
    have hdisj := S.geo.fresh_layer_disjoint hx
    ext a
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_erase,Finset.mem_insert]
    constructor
    · intro ha
      rcases ha with ⟨hat,ha⟩|⟨ha,hω⟩
      · have hn : a≠x := by
          intro he;subst a
          exact S.legalVacancy_root_not_live ht hat ha
        rw [htok] at ha
        obtain ⟨hreg,hω,hnot⟩ := Finset.mem_filter.mp ha
        exact ⟨Or.inl ⟨hn,hreg⟩,hω,by tauto⟩
      · have hnot : a∉used := fun hu=>Finset.disjoint_left.mp hdisj ha (hused hu)
        have hat : a≠t := by
          intro he; subst a
          exact Finset.disjoint_left.mp hdisj ha ht_exposed
        exact ⟨Or.inr ha,hω,by tauto⟩
    · rintro ⟨hreg,hω,hnot⟩
      rcases hreg with ⟨hax,ha⟩|ha
      · left
        refine ⟨by tauto,?_⟩
        rw [htok]
        exact Finset.mem_filter.mpr ⟨ha,hω,by tauto⟩
      · exact Or.inr ⟨ha,hω⟩

theorem physicalRun_occupation (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) :
    occupationInvariant ω (physicalSearchRun hb p ω n) (physicalConsumed hb p ω n) := by
  induction n with
  | zero => exact occupation_initial ω
  | succ n ih =>
    let S := physicalSearchRun hb p ω n
    by_cases h:S.tokens.Nonempty
    · rw [physicalSearchRun_step hb p ω n h]
      simp only [physicalConsumed]
      change occupationInvariant ω _ (if hn:S.tokens.Nonempty then _ else _)
      rw [dif_pos h]
      let x := S.eligibleChoice h
      have hx := Finset.mem_filter.mp (S.eligibleChoice_mem h)
      exact occupation_succeed ω S _ ih x (p.select S x hx.2) hx.1 (p.legal S x hx.2)
    · simp [physicalSearchRun,physicalConsumed,h,S]
      exact ih

theorem physicalRun_consumed_fresh (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h : (physicalSearchRun hb p ω n).tokens.Nonempty) :
    let S := physicalSearchRun hb p ω n
    let x := S.eligibleChoice h
    let hx := Finset.mem_filter.mp (S.eligibleChoice_mem h)
    p.select S x hx.2∉physicalConsumed hb p ω n := by
  dsimp only
  have hInv := physicalRun_occupation hb p ω n
  have he := p.legal (physicalSearchRun hb p ω n) _ (Finset.mem_filter.mp
     ((physicalSearchRun hb p ω n).eligibleChoice_mem h)).2
  have hh := (Finset.mem_inter.mp he.1).1
  rw [hInv.2] at hh
  exact (Finset.mem_filter.mp hh).2.2

#print axioms occupation_succeed
#print axioms physicalRun_occupation
#print axioms physicalRun_consumed_fresh
end PushyBethe
