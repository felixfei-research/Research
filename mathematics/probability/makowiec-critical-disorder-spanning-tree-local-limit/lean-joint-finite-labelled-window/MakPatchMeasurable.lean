import MakCostPatchSpec
open MeasureTheory Set Filter Finset
open scoped Topology
namespace MakWindow
variable {Ω U V : Type*} [MeasurableSpace Ω]

theorem graph_le_hops_measurable [Countable V] (G : Ω → SimpleGraph V)
    (hAdj : ∀ i j, MeasurableSet {ω | (G ω).Adj i j})
    (r : ℕ) (x y : V) :
    MeasurableSet {ω | ∃ p : (G ω).Walk x y, p.length ≤ r} := by
  classical
  induction r generalizing x with
  | zero =>
    by_cases he : x=y
    · subst y
      have he' : {ω | ∃ p : (G ω).Walk x x, p.length ≤ 0} = univ := by
        ext ω
        exact iff_of_true ⟨SimpleGraph.Walk.nil,by simp⟩ trivial
      rw [he']
      exact MeasurableSet.univ
    · have he' : {ω | ∃ p : (G ω).Walk x y, p.length ≤ 0} = ∅ := by
        ext ω
        constructor
        · rintro ⟨p,hp⟩
          cases p with
          | nil => exact (he rfl).elim
          | cons _ _ => simp at hp
        · simp
      rw [he']
      exact MeasurableSet.empty
  | succ r ih =>
    have he : {ω | ∃ p : (G ω).Walk x y,p.length ≤ r+1} =
        ({ω | x=y} : Set Ω) ∪ ⋃ z : V,
          {ω | (G ω).Adj x z} ∩ {ω | ∃ p : (G ω).Walk z y,p.length ≤ r} := by
      ext ω
      simp only [mem_setOf_eq,mem_union,mem_iUnion,mem_inter_iff]
      constructor
      · rintro ⟨p,hp⟩
        cases p with
        | nil => exact Or.inl rfl
        | cons ha p => exact Or.inr ⟨_,ha,p,by simpa using hp⟩
      · rintro (he|⟨z,hz,p,hp⟩)
        · subst y
          exact ⟨SimpleGraph.Walk.nil,by simp⟩
        · exact ⟨SimpleGraph.Walk.cons hz p,by simpa using Nat.succ_le_succ hp⟩
    rw [he]
    exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun z => (hAdj _ _).inter (ih z))

structure MeasurableCostPatch (A : Ω → CostPatch V) : Prop where
  vertices : ∀ v, MeasurableSet {ω | v ∈ (A ω).vertices}
  adjacent : ∀ i j, MeasurableSet {ω | (A ω).adjacent i j}
  cost : ∀ i j, Measurable (fun ω => (A ω).cost i j)

theorem event_iff_measurable {p q : Ω→Prop}
    (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω ↔ q ω} := by
  have he : {ω | p ω ↔ q ω} = ({ω | p ω}∩{ω | q ω}) ∪
      ({ω | p ω}ᶜ∩{ω | q ω}ᶜ) := by
    ext ω
    simp only [mem_setOf_eq,mem_inter_iff,mem_union,mem_compl_iff]
    tauto
  rw [he]
  exact (hp.inter hq).union (hp.compl.inter hq.compl)

theorem event_imp_measurable {p q : Ω→Prop}
    (hp : MeasurableSet {ω | p ω}) (hq : MeasurableSet {ω | q ω}) :
    MeasurableSet {ω | p ω → q ω} := by
  classical
  have he : {ω | p ω → q ω} = {ω | p ω}ᶜ ∪ {ω | q ω} := by
    ext ω
    simp only [mem_setOf_eq,mem_union,mem_compl_iff]
    tauto
  rw [he]
  exact hp.compl.union hq

theorem matched_cost_patch_measurable [Countable U] [Countable V] [DecidableEq V]
    (A : Ω → CostPatch U) (B : Ω → CostPatch V)
    (hA : MeasurableCostPatch A) (hB : MeasurableCostPatch B)
    (e : U ↪ V) (δ : ℝ) :
    MeasurableSet {ω | (A ω).matches (B ω) e δ} := by
  classical
  have hImage (v : V) : MeasurableSet {ω | ∃ a∈(A ω).vertices,e a=v} := by
    have he : {ω | ∃ a∈(A ω).vertices,e a=v} =
        ⋃ a : U, {ω | a ∈ (A ω).vertices} ∩ {ω | e a=v} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    rw [he]
    exact MeasurableSet.iUnion fun a => (hA.vertices a).inter (MeasurableSet.const _)
  have h1 : MeasurableSet {ω | ∀ b,b∈(B ω).vertices ↔ ∃ a∈(A ω).vertices,e a=b} := by
    have h1' (b : V) : MeasurableSet {ω | b∈(B ω).vertices ↔ ∃ a∈(A ω).vertices,e a=b} :=
      event_iff_measurable (hB.vertices b) (hImage b)
    simpa only [Set.iInter_setOf] using MeasurableSet.iInter h1'
  have h2 (a b : U) : MeasurableSet {ω | (A ω).adjacent a b → |(A ω).cost a b-(B ω).cost (e a) (e b)|≤δ} :=
    event_imp_measurable (hA.adjacent a b) (measurableSet_le (continuous_abs.measurable.comp ((hA.cost a b).sub (hB.cost _ _))) measurable_const)
  have h3 (a b : U) : MeasurableSet
    {ω | a∈(A ω).vertices → b∈(A ω).vertices →
      ((A ω).adjacent a b ↔ (B ω).adjacent (e a) (e b)) ∧
      ((A ω).adjacent a b → |(A ω).cost a b-(B ω).cost (e a) (e b)|≤δ)} :=
    event_imp_measurable (hA.vertices a) (event_imp_measurable (hA.vertices b)
      ((event_iff_measurable (hA.adjacent a b) (hB.adjacent (e a) (e b))).inter (h2 a b)))
  have h4 : MeasurableSet {ω | ∀ a, ∀ b, a∈(A ω).vertices → b∈(A ω).vertices →
      ((A ω).adjacent a b ↔ (B ω).adjacent (e a) (e b)) ∧
      ((A ω).adjacent a b → |(A ω).cost a b-(B ω).cost (e a) (e b)|≤δ)} := by
    simpa only [Set.iInter_setOf] using MeasurableSet.iInter fun a => MeasurableSet.iInter (h3 a)
  have h4' : MeasurableSet {ω | ∀ a∈(A ω).vertices, ∀ b∈(A ω).vertices,
      ((A ω).adjacent a b ↔ (B ω).adjacent (e a) (e b)) ∧
      ((A ω).adjacent a b → |(A ω).cost a b-(B ω).cost (e a) (e b)|≤δ)} := by
    convert h4 using 1
    ext ω
    simp only [mem_setOf_eq]
    exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩
  exact h1.inter h4'

end MakWindow
