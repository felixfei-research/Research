import MakOriginalEq3
open Set Filter MeasureTheory
open scoped ENNReal
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E] [Countable V] [Countable E]

theorem incident_cost_measurable (N : Ω→Network V E) (p : Ω→E→Prop) (o : Ω→V)
    (hp : ∀ e,MeasurableSet {ω | p ω e})
    (hh : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (ht : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (hc : ∀ e,Measurable (fun ω => (N ω).conductance e)) :
    Measurable (fun ω => incidentCost (N ω) (p ω) (o ω)) := by
  classical
  have hEq (f : Ω→V) (hf : ∀ i,MeasurableSet {ω | f ω=i}) :
      MeasurableSet {ω | f ω=o ω} := by
    have h : {ω | f ω=o ω} = ⋃ i : V, {ω | f ω=i} ∩ {ω | o ω=i} := by
      ext ω
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨i,h,k⟩ => h.trans k.symm⟩
    rw [h]
    exact MeasurableSet.iUnion fun i => (hf i).inter (ho i)
  unfold incidentCost
  exact Measurable.ennreal_tsum fun e =>
    Measurable.ite ((hp e).inter
      ((hEq (fun ω => (N ω).head e) (hh e)).union (hEq (fun ω => (N ω).tail e) (ht e))))
      (ENNReal.measurable_ofReal.comp (hc e)) measurable_const

theorem actual_star_degree_measurable (N : Ω→Network V E) (lo : Ω→E→Prop)
    (S : Ω→V→Finset E) (o : Ω→V)
    (hS : ∀ ω i e,e∈S ω i ↔ lo ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i))
    (hlo : ∀ e,MeasurableSet {ω | lo ω e})
    (hh : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (ht : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (ho : ∀ i,MeasurableSet {ω | o ω=i}) :
    Measurable (fun ω => (S ω (o ω)).card) := by
  apply measurable_to_countable'
  intro d
  have h (i : V) : MeasurableSet {ω | (S ω i).card=d} := by
    have hm := cutoff_incident_card_meas N lo S hS hlo hh ht i
    have he : {ω | (S ω i).card=d} = (fun ω => ((S ω i).card:ℝ≥0∞)) ⁻¹' {(d:ℝ≥0∞)} := by
      ext ω
      simp
    rw [he]
    exact hm (measurableSet_singleton _)
  have h' : {ω | (S ω (o ω)).card=d} =
      ⋃ i : V, {ω | o ω=i} ∩ {ω | (S ω i).card=d} := by
    ext ω
    simp only [mem_iUnion,mem_setOf_eq,mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨i,h,k⟩ => h.symm ▸ k⟩
  change MeasurableSet {ω | (S ω (o ω)).card=d}
  rw [h']
  exact MeasurableSet.iUnion fun i => (ho i).inter (h i)

end MakWindow
