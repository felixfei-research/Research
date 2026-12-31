import KlingerWalkerPhysical
noncomputable section
open Set MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PushyBethe
variable {b k : ℕ} {σ : Type*} [MeasurableSpace σ]

instance : MeasurableSpace (Finset Address) := ⊤
instance : MeasurableSingletonClass (Finset Address) := ⟨fun _=>trivial⟩
instance : MeasurableSpace (Option (Finset Address)) := ⊤
instance : MeasurableSingletonClass (Option (Finset Address)) := ⟨fun _=>trivial⟩

theorem coneAvailable_measurable (b k : ℕ) (x : Address) (U : Finset Address) :
    Measurable (fun ω : SiteField=>coneAvailable b k ω x U) := by
  apply measurable_to_countable'
  intro A
  have he : (fun ω : SiteField=>coneAvailable b k ω x U) ⁻¹' {A}=
      ⋂ y : Address,if y∈A then {ω | y∈coneAvailable b k ω x U} else {ω | y∈coneAvailable b k ω x U}ᶜ := by
    ext ω; simp only [mem_preimage,mem_singleton_iff,mem_iInter]
    constructor
    · intro h y; split_ifs <;> simp_all
    · intro h; ext y; specialize h y; split_ifs at h <;> simp_all
  rw [he]
  apply MeasurableSet.iInter
  intro y
  have hm : MeasurableSet {ω : SiteField | y∈coneAvailable b k ω x U} := by
    by_cases hy:y∈descBall b x k ∧ y∉U
    · have hh : MeasurableSet {ω : SiteField | ω (Sum.inl y)=true} := (measurableSet_singleton true).preimage (measurable_pi_apply _)
      simpa [coneAvailable,hy.1,hy.2] using hh
    · have he : {ω : SiteField | y∈coneAvailable b k ω x U}=∅ := by
        ext ω; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro h; have hh:=Finset.mem_filter.mp h; exact hy ⟨hh.1,hh.2.2⟩
      rw [he]; exact MeasurableSet.empty
  split_ifs; exact hm; exact hm.compl

theorem pathStep_route_measurable (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (x : Address) (U : Option (Finset Address)) :
    Measurable (fun q : σ×SiteField=>pathStep (R q.1) q.2 x U) := by
  cases U with
  | none => exact measurable_const
  | some U =>
    apply measurable_to_countable'
    intro V
    let A (q : σ×SiteField):=coneAvailable b k q.2 x U
    have hA:Measurable A := (coneAvailable_measurable b k x U).comp measurable_snd
    let K (S : Finset Address) (s : σ) : Option (Finset Address) :=
      if S.Nonempty then some (insert ((R s).terminal x S) U) else none
    have hK (S : Finset Address) : Measurable (K S) := by
      unfold K; split_ifs
      · exact (measurable_of_countable (fun a : Address=>some (insert a U))).comp (hR x S)
      · exact measurable_const
    have he : (fun q : σ×SiteField=>pathStep (R q.1) q.2 x (some U)) ⁻¹' {V}=
        ⋃ S : Finset Address,(A ⁻¹' {S}) ∩ ((K S ∘ Prod.fst) ⁻¹' {V}) := by
      ext q
      simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff,Function.comp_def]
      change K (A q) q.1=V ↔ _
      exact ⟨fun h=>⟨_,rfl,h⟩,fun ⟨S,hS,hV⟩=>hS ▸ hV⟩
    rw [he]
    exact MeasurableSet.iUnion fun S=>((measurableSet_singleton S).preimage hA).inter
      ((measurableSet_singleton V).preimage ((hK S).comp measurable_fst))

theorem pathUsed_route_measurable (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (x : Address) :
    Measurable (fun q : σ×SiteField=>pathUsed (R q.1) q.2 x) := by
  induction x using List.reverseRecOn with
  | nil => simp only [pathUsed_nil]; exact measurable_const
  | append_singleton a j ih =>
    apply measurable_to_countable'
    intro V
    have he : (fun q : σ×SiteField=>pathUsed (R q.1) q.2 (a++[j])) ⁻¹' {V} =
        ⋃ U : Option (Finset Address),((fun q : σ×SiteField=>pathUsed (R q.1) q.2 a) ⁻¹' {U}) ∩
          ((fun q : σ×SiteField=>pathStep (R q.1) q.2 (a++[j]) U) ⁻¹' {V}) := by
      ext q
      simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_inter_iff,pathUsed_child]
      exact ⟨fun h=>⟨_,rfl,h⟩,fun ⟨U,hU,hV⟩=>hU ▸ hV⟩
    rw [he]
    exact MeasurableSet.iUnion fun U=>((measurableSet_singleton U).preimage ih).inter
      ((measurableSet_singleton V).preimage (pathStep_route_measurable R hR _ U))

theorem actualWalkable_route_measurable (hb : 0<b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (x : Address) :
    MeasurableSet {q : σ×SiteField | x∈actualWalkable hb (R q.1).toPolicy q.2} := by
  by_cases hx:rootedAddress b x
  · have he : {q : σ×SiteField | x∈actualWalkable hb (R q.1).toPolicy q.2} =
        (fun q : σ×SiteField=>pathUsed (R q.1) q.2 x) ⁻¹' {none}ᶜ := by
      ext q; simp only [mem_setOf_eq,mem_preimage,mem_compl_iff,mem_singleton_iff]
      constructor
      · intro h; obtain ⟨U,hU⟩:=actualWalkable_path_some hb (R q.1) q.2 h; rw [hU]; simp
      · intro h; cases hh:pathUsed (R q.1) q.2 x with
        | none => exact False.elim (h hh)
        | some U => exact path_some_actualWalkable hb (R q.1) q.2 hx hh
    rw [he]
    exact (measurableSet_singleton _).compl.preimage (pathUsed_route_measurable R hR x)
  · have he : {q : σ×SiteField | x∈actualWalkable hb (R q.1).toPolicy q.2}=∅ := by
      ext q; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h=>hx (((physical_static_tree_exact hb (R q.1) q.2 x).mp h).1)
    rw [he]; exact MeasurableSet.empty

#print axioms actualWalkable_route_measurable
end PushyBethe
