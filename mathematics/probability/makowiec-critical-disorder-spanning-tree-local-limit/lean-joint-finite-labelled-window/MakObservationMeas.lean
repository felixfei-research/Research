import MakObservationSlots
open Set Filter Finset MeasureTheory
namespace MakWindow
variable {Ω U V : Type*} [MeasurableSpace Ω] [DecidableEq U] [DecidableEq V]
    [Countable U] [Encodable V]

theorem observed_bond_membership_measurable (A : Ω→CostPatch U) (hA : MeasurableCostPatch A)
    (e : Ω→U ↪ V) (hE : ∀ i j,MeasurableSet {ω | e ω i=j}) (z : V×V) :
    MeasurableSet {ω | z∈chartBondPairs (A ω) (e ω)} := by
  let T (a b : U) := {ω | a∈(A ω).vertices} ∩
    {ω | b∈(A ω).vertices} ∩ {ω | e ω a=z.1} ∩ {ω | e ω b=z.2} ∩
      {ω | (A ω).adjacent a b} ∩ {ω : Ω | Encodable.encode z.1 < Encodable.encode z.2}
  have hT (a b) : MeasurableSet (T a b) :=
    (((((hA.vertices a).inter (hA.vertices b)).inter (hE a z.1)).inter (hE b z.2)).inter
      (hA.adjacent a b)).inter (MeasurableSet.const _)
  have he : {ω | z∈chartBondPairs (A ω) (e ω)} = ⋃ a : U, ⋃ b : U,T a b := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,T,mem_inter_iff,chartBondPairs_mem]
    constructor
    · rintro ⟨a,ha,b,hb,he₁,he₂,had,hr⟩
      exact ⟨a,b,⟨⟨⟨⟨⟨ha,hb⟩,he₁⟩,he₂⟩,had⟩,hr⟩⟩
    · rintro ⟨a,b,⟨⟨⟨⟨⟨ha,hb⟩,he₁⟩,he₂⟩,had⟩,hr⟩⟩
      exact ⟨a,ha,b,hb,he₁,he₂,had,hr⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => hT a b

theorem chart_bond_set_measurable (A : Ω→CostPatch U) (hA : MeasurableCostPatch A)
    (e : Ω→U ↪ V) (hE : ∀ i j,MeasurableSet {ω | e ω i=j}) :
    @Measurable Ω (Finset (V×V)) _ ⊤ (fun ω => chartBondPairs (A ω) (e ω)) := by
  letI : MeasurableSpace (Finset (V×V)) := ⊤
  haveI : MeasurableSingletonClass (Finset (V×V)) := ⟨fun _ => trivial⟩
  apply measurable_to_countable'
  intro Q
  have he : ((fun ω => chartBondPairs (A ω) (e ω)) ⁻¹' {Q}) =
      ⋂ z : V×V,{ω | z∈chartBondPairs (A ω) (e ω) ↔ z∈Q} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,mem_iInter,mem_setOf_eq]
    exact ⟨fun h z => h ▸ Iff.rfl,Finset.ext⟩
  rw [he]
  apply MeasurableSet.iInter
  intro z
  by_cases hz : z∈Q
  · simpa only [hz,iff_true] using observed_bond_membership_measurable A hA e hE z
  · simpa only [hz,iff_false,←compl_setOf] using (observed_bond_membership_measurable A hA e hE z).compl

end MakWindow
