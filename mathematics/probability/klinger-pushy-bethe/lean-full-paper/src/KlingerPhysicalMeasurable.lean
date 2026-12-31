import KlingerNetworkEnergy

noncomputable section
open Set MeasureTheory
open Classical
namespace PushyBethe
variable {b k : ℕ}

instance : MeasurableSpace (SearchState b k) := ⊤
instance : MeasurableSingletonClass (SearchState b k) := ⟨fun _=>trivial⟩
instance : Countable (SearchState b k) := by
  let f (S : SearchState b k) := (S.geo.frontier,S.geo.visited,S.tokens)
  apply Function.Injective.countable (f:=f)
  intro S T h
  rcases S with ⟨S,s,hs,hs'⟩; rcases T with ⟨T,t,ht,ht'⟩
  rcases S with ⟨a,b,_,_,_⟩; rcases T with ⟨c,d,_,_,_⟩
  change (a,b,s)=(c,d,t) at h
  obtain ⟨rfl,rfl,rfl⟩:=Prod.mk.inj h |>.imp_right Prod.mk.inj
  rfl

theorem blockCommit_measurable (B : VacancyBlock b k) :
    Measurable (fun ω : Address ⊕ ℕ→Bool=>physicalBlockCommit B ω) := by
  let f (ω : Address ⊕ ℕ→Bool) : Finset Address := B.sites.filter (fun a=>ω (Sum.inl a)=true)
  letI : MeasurableSpace (Finset Address) := ⊤
  haveI : MeasurableSingletonClass (Finset Address) := ⟨fun _=>trivial⟩
  have hf : Measurable f := by
    apply measurable_to_countable'
    intro A
    by_cases hA:A⊆B.sites
    · have he : f ⁻¹' {A}=⋂ a : B.sites, {ω : Address ⊕ ℕ→Bool | ω (Sum.inl a.val)=(if a.val∈A then true else false)} := by
        ext ω
        simp only [mem_preimage,mem_singleton_iff,mem_iInter,mem_setOf_eq]
        constructor
        · intro h a
          have he : ω (Sum.inl a.val)=true ↔ a.val∈A := by rw [←h]; simp [f,a.property]
          by_cases ha:a.val∈A <;> simpa [ha] using he
        · intro h
          ext a
          simp only [f,Finset.mem_filter]
          by_cases ha:a∈B.sites
          · specialize h ⟨a,ha⟩
            by_cases hmem:a∈A <;> simp_all
          · exact ⟨fun hh=>False.elim (ha hh.1),fun hh=>False.elim (ha (hA hh))⟩
      rw [he]
      exact MeasurableSet.iInter fun a=>(measurableSet_singleton _).preimage (measurable_pi_apply _)
    · have he : f ⁻¹' {A}=∅ := by
        ext ω
        simp only [mem_preimage,mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
        intro he
        exact hA (he ▸ Finset.filter_subset _ _)
      rw [he]; exact MeasurableSet.empty
  let g (A : Finset Address) : SearchState b k :=
    if h:A⊆B.sites then B.commit A h else B.commit ∅ (Finset.empty_subset _)
  have hg : Measurable g := measurable_of_countable _
  have he : (fun ω=>physicalBlockCommit B ω)=g ∘ f := by
    funext ω
    unfold physicalBlockCommit g f Function.comp
    dsimp only; rw [dif_pos (Finset.filter_subset _ _)]
  rw [he]
  exact hg.comp hf

theorem physicalRun_measurable (hb : 0<b) (p : RoutePolicy b k) (n : ℕ) :
    Measurable (fun ω : Address ⊕ ℕ→Bool=>physicalSearchRun hb p ω n) := by
  induction n with
  | zero => exact blockCommit_measurable _
  | succ n ih =>
    apply measurable_to_countable'
    intro V
    let K (S : SearchState b k) (ω : Address ⊕ ℕ→Bool) : SearchState b k :=
      if h:S.tokens.Nonempty then physicalBlockCommit (S.nextBlock hb p h) ω else S
    have hK (S : SearchState b k) : Measurable (K S) := by
      unfold K
      split_ifs
      · exact blockCommit_measurable _
      · exact measurable_const
    have he : (fun ω=>physicalSearchRun hb p ω (n+1)) ⁻¹' {V} =
        ⋃ S : SearchState b k, ((fun ω=>physicalSearchRun hb p ω n) ⁻¹' {S}) ∩ (K S ⁻¹' {V}) := by
      ext ω
      simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff]
      exact ⟨fun h=>⟨_,rfl,h⟩,fun ⟨S,hS,hK⟩=>by rw [←hS] at hK; exact hK⟩
    rw [he]
    exact MeasurableSet.iUnion fun S=>((measurableSet_singleton S).preimage ih).inter
      ((measurableSet_singleton V).preimage (hK S))

theorem actualWalkable_mem_measurable (hb : 0<b) (p : RoutePolicy b k) (a : Address) :
    MeasurableSet {ω : Address ⊕ ℕ→Bool | a∈actualWalkable hb p ω} := by
  have he : {ω : Address ⊕ ℕ→Bool | a∈actualWalkable hb p ω}=
      ⋃ n,(fun ω=>physicalSearchRun hb p ω n) ⁻¹' {S | a∈S.geo.visitedWithRoot} := by
    ext ω; simp [actualWalkable]
  rw [he]
  exact MeasurableSet.iUnion fun n=>(show MeasurableSet {S : SearchState b k | a∈S.geo.visitedWithRoot} from trivial).preimage
    (physicalRun_measurable hb p n)

#print axioms physicalRun_measurable
#print axioms actualWalkable_mem_measurable
end PushyBethe
