import MakFullKernelLawMeas
open Set Filter Finset MeasureTheory
open scoped ENNReal Topology
namespace MakWindow
variable {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V] [Countable V]

theorem random_finset_membership_meas (B : Ω→V→Finset V) (u : Ω→V)
    (hB : ∀ i j,MeasurableSet {ω | j∈B ω i})
    (hu : ∀ i,MeasurableSet {ω | u ω=i}) (j : V) :
    MeasurableSet {ω | j∈B ω (u ω)} := by
  have h : {ω | j∈B ω (u ω)} = ⋃ i : V, {ω | u ω=i} ∩ {ω | j∈B ω i} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨i,h,h'⟩ => h.symm ▸ h'⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => (hu i).inter (hB i j)

theorem measurable_finset_card_from_membership (F : Ω→Finset V)
    (hF : ∀ v,MeasurableSet {ω | v∈F ω}) :
    Measurable (fun ω => (F ω).card) := by
  classical
  let f (ω : Ω) (v : V) : ℝ≥0∞ := if v∈F ω then 1 else 0
  have hT (ω) : (∑' v, f ω v)=((F ω).card:ℝ≥0∞) := by
    rw [tsum_eq_sum (s := F ω)]
    · calc
        _ = ∑ _v∈F ω,(1:ℝ≥0∞) := sum_congr rfl fun v hv => if_pos hv
        _ = _ := by simp
    · intro v hv
      exact if_neg hv
  have hM : Measurable (fun ω => ((F ω).card:ℝ≥0∞)) := by
    simp_rw [←hT]
    exact Measurable.ennreal_tsum fun v => Measurable.ite (hF v) measurable_const measurable_const
  apply measurable_to_countable'
  intro k
  have he : ((fun ω => (F ω).card) ⁻¹' {k}) =
      ((fun ω => ((F ω).card:ℝ≥0∞)) ⁻¹' {(k:ℝ≥0∞)}) := by
    ext ω
    simp
  rw [he]
  exact hM (measurableSet_singleton _)

theorem measured_window_event (B B₂ : Ω→V→Finset V) (o : Ω→V) (err : Ω→V→ℝ≥0∞)
    (hB : ∀ i j,MeasurableSet {ω | j∈B ω i})
    (hB₂ : ∀ i j,MeasurableSet {ω | j∈B₂ ω i})
    (ho : ∀ i,MeasurableSet {ω | o ω=i})
    (he : ∀ i,Measurable (fun ω => err ω i))
    (t : ℝ≥0∞) (M : ℕ) :
    MeasurableSet {ω | (B₂ ω (o ω)).card≤M ∧ ∃ j∈B ω (o ω),t≤err ω j} := by
  have hC := measurable_finset_card_from_membership (fun ω => B₂ ω (o ω))
    (random_finset_membership_meas B₂ o hB₂ ho)
  have hA : {ω | ∃ j∈B ω (o ω),t≤err ω j} =
      ⋃ j : V,{ω | j∈B ω (o ω)} ∩ {ω | t≤err ω j} := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
  have hM : MeasurableSet {ω | ∃ j∈B ω (o ω),t≤err ω j} := by
    rw [hA]
    exact MeasurableSet.iUnion fun j => (random_finset_membership_meas B o hB ho j).inter
      (measurableSet_le measurable_const (he j))
  exact (measurableSet_le hC measurable_const).inter hM
end MakWindow
