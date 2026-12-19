import MakActualSampledVisibility
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Countable V] [Countable E]

theorem near_succ_event {G : V→V→Prop} {o y : V} {j : ℕ} :
    Near G o (j+1) y ↔ Near G o j y ∨ ∃ x,Near G o j x ∧ G x y := by
  constructor
  · intro h
    cases h with
    | stay p => exact Or.inl p
    | step p q => exact Or.inr ⟨_,p,q⟩
  · rintro (h|⟨x,h,h'⟩)
    · exact .stay h
    · exact .step h h'

theorem near_random_measurable (o : Ω→V) (G : Ω→V→V→Prop)
    (ho : ∀ x,MeasurableSet {ω | o ω=x}) (hg : ∀ x y,MeasurableSet {ω | G ω x y})
    (r : ℕ) (y : V) : MeasurableSet {ω | Near (G ω) (o ω) r y} := by
  induction r generalizing y with
  | zero =>
    convert ho y using 1
    ext ω
    change Near (G ω) (o ω) 0 y ↔ o ω=y
    exact ⟨fun h => by cases h; rfl,fun h => h ▸ Near.zero⟩
  | succ r ih =>
    have he : {ω | Near (G ω) (o ω) (r+1) y} =
      {ω | Near (G ω) (o ω) r y} ∪ ⋃ x : V,{ω | Near (G ω) (o ω) r x}∩{ω | G ω x y} := by
      ext ω
      simp only [Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq,near_succ_event]
    rw [he]
    exact (ih y).union (MeasurableSet.iUnion fun x => (ih x).inter (hg x y))

theorem sampled_adj_measurable (N : Ω→Network V E) (marks : Ω→E→Bool)
    (hh : ∀ f v,MeasurableSet {ω | (N ω).head f=v})
    (ht : ∀ f v,MeasurableSet {ω | (N ω).tail f=v})
    (hm : ∀ f,Measurable (fun ω => marks ω f))
    (x y : V) : MeasurableSet {ω | sampledAdj (N ω) (marks ω) x y} := by
  have he : {ω | sampledAdj (N ω) (marks ω) x y} =
      ⋃ f : E, (({ω | (N ω).head f=x}∩{ω | (N ω).tail f=y})∪
        ({ω | (N ω).head f=y}∩{ω | (N ω).tail f=x}))∩{ω | marks ω f=true} := by
    ext ω
    simp [sampledAdj,endpoints]
  rw [he]
  exact MeasurableSet.iUnion fun f => (((hh f x).inter (ht f y)).union
    ((hh f y).inter (ht f x))).inter (hm f (measurableSet_singleton true))

theorem measurable_physicalSampledShape (o : Ω→V) (G : Ω→V→V→Prop)
    (e : Ω→V↪PWVertex) (he : ∀ x z,MeasurableSet {ω | e ω x=z})
    (ho : ∀ x,MeasurableSet {ω | o ω=x}) (hg : ∀ x y,MeasurableSet {ω | G ω x y}) (r : ℕ) :
    Measurable (fun ω => physicalSampledShape (G ω) (o ω) (e ω) r) := by
  classical
  let P ω := physicalSampledShapeSet (G ω) (o ω) (e ω) r
  have hMe (z : PWVertex×PWVertex) : MeasurableSet {ω | z∈P ω} := by
    let U a c := {ω | Near (G ω) (o ω) r a} ∩ {ω | Near (G ω) (o ω) r c} ∩
      {ω | e ω a=z.1} ∩ {ω | e ω c=z.2} ∩ {ω | G ω a c} ∩
      {ω : Ω | Encodable.encode z.1<Encodable.encode z.2}
    have hU (a c) : MeasurableSet (U a c) :=
      (((((near_random_measurable o G ho hg r a).inter (near_random_measurable o G ho hg r c)).inter
        (he a z.1)).inter (he c z.2)).inter (hg a c)).inter (MeasurableSet.const _)
    have hEq : {ω | z∈P ω}= ⋃ a : V,⋃ c : V,U a c := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,P,U,physicalSampledShapeSet]
      constructor
      · rintro ⟨a,c,ha,hc,h₁,h₂,hg,hlt⟩
        exact ⟨a,c,⟨⟨⟨⟨⟨ha,hc⟩,h₁⟩,h₂⟩,hg⟩,hlt⟩⟩
      · rintro ⟨a,c,⟨⟨⟨⟨⟨ha,hc⟩,h₁⟩,h₂⟩,hg⟩,hlt⟩⟩
        exact ⟨a,c,ha,hc,h₁,h₂,hg,hlt⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c => hU a c
  have hm (q : BondShape) : MeasurableSet {ω | P ω=(q:Set (PWVertex×PWVertex))} := by
    have he : {ω | P ω=(q:Set (PWVertex×PWVertex))} =
        ⋂ z : PWVertex×PWVertex,{ω | z∈P ω ↔ z∈q} := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      exact ⟨fun h z => h ▸ Iff.rfl,Set.ext⟩
    rw [he]
    refine MeasurableSet.iInter fun z => ?_
    by_cases h : z∈q
    · simpa only [h,iff_true] using hMe z
    · simpa only [h,iff_false,←compl_setOf] using (hMe z).compl
  have hf : MeasurableSet {ω | (P ω).Finite} := by
    have he : {ω | (P ω).Finite} = ⋃ q : BondShape,{ω | P ω=(q:Set (PWVertex×PWVertex))} := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_iUnion]
      exact ⟨fun h => ⟨h.toFinset,by simp⟩,fun ⟨q,h⟩ => h.symm ▸ q.finite_toSet⟩
    rw [he]
    exact MeasurableSet.iUnion hm
  apply measurable_to_countable'
  intro q
  have he : {ω | physicalSampledShape (G ω) (o ω) (e ω) r=q} =
      {ω | P ω=(q:Set (PWVertex×PWVertex))} ∪
        ({ω | (P ω).Finite}ᶜ ∩ {ω : Ω | q=∅}) := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    change (if h : (P ω).Finite then h.toFinset else ∅)=q ↔ _
    by_cases hh : (P ω).Finite
    · rw [dif_pos hh]
      constructor
      · intro h
        exact Or.inl (by rw [←h]; simp)
      · rintro (h|⟨h,_⟩)
        · exact Finset.ext fun z => hh.mem_toFinset.trans (h ▸ Iff.rfl)
        · contradiction
    · rw [dif_neg hh]
      have hneq : P ω≠(q:Set (PWVertex×PWVertex)) := fun h => hh (h.symm ▸ q.finite_toSet)
      simp [hneq,hh,eq_comm]
  change MeasurableSet {ω | physicalSampledShape (G ω) (o ω) (e ω) r=q}
  rw [he]
  exact (hm q).union (hf.compl.inter (MeasurableSet.const _))

end MakWindow
