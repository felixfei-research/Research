import MakRootWindowCount
open Filter Finset MeasureTheory Set
open scoped Topology
namespace MakWindow

noncomputable def markedInducedShape (Q : BondShape) (m : FiberIndex Q→Bool) (r : ℕ) : BondShape := by
  classical
  exact ((Q.attach).filter (fun i => m i=true ∧ Near (markedChartAdj Q m) [] r i.val.1 ∧
    Near (markedChartAdj Q m) [] r i.val.2)).image Subtype.val

theorem marked_induced_shape_mem (Q : BondShape) (m : FiberIndex Q→Bool) (r : ℕ) (z : PWVertex×PWVertex) :
    z∈markedInducedShape Q m r ↔ ∃ i : FiberIndex Q, i.val=z ∧ m i=true ∧
      Near (markedChartAdj Q m) [] r z.1 ∧ Near (markedChartAdj Q m) [] r z.2 := by
  classical
  unfold markedInducedShape
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_attach,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨i,rfl,hi⟩
  · rintro ⟨i,rfl,hi⟩; exact ⟨i,hi,rfl⟩

theorem marked_induced_shape_subset (Q : BondShape) (m : FiberIndex Q→Bool) (r : ℕ) :
    markedInducedShape Q m r⊆Q := by
  intro z hz
  obtain ⟨i,rfl,_⟩ := (marked_induced_shape_mem Q m r z).mp hz
  exact i.property

noncomputable def markedInducedLabels (Q : BondShape) (m : FiberIndex Q→Bool) (r : ℕ)
    (x : FiberIndex Q→ℝ) (i : FiberIndex (markedInducedShape Q m r)) : ℝ :=
    x ⟨i.val,marked_induced_shape_subset Q m r i.property⟩

theorem continuous_marked_induced_labels (Q : BondShape) (m : FiberIndex Q→Bool) (r : ℕ) :
    Continuous (markedInducedLabels Q m r) := by
  apply continuous_pi
  intro i
  exact continuous_apply (⟨i.val,marked_induced_shape_subset Q m r i.property⟩ : FiberIndex Q)

/-- The finite-cutoff model test evaluates the whole induced marked ball,
including the original cost coordinate of every retained edge. It is a
bounded continuous test on each genuine labelled window fiber. -/
theorem induced_sampled_tests_of_joint
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : ℕ→Ω→BondShape) (Q₀ : Ω→BondShape)
    (m : ∀ n ω,FiberIndex (Q n ω)→Bool) (m₀ : ∀ ω,FiberIndex (Q₀ ω)→Bool)
    (x : ∀ n ω,FiberIndex (Q n ω)→ℝ) (x₀ : ∀ ω,FiberIndex (Q₀ ω)→ℝ) (r : ℕ)
    (hjoint : ∀ (Φ : (Q : BondShape)→(FiberIndex Q→ℝ)→(FiberIndex Q→Bool)→ℝ) C,
      0≤C → (∀ q σ,Continuous (fun y => Φ q y σ))→(∀ q y σ,|Φ q y σ|≤C) →
      Tendsto (fun n => ∫ ω,Φ (Q n ω) (x n ω) (m n ω) ∂μ) atTop
        (𝓝 (∫ ω,Φ (Q₀ ω) (x₀ ω) (m₀ ω) ∂μ)))
    (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (C : ℝ) (hC : 0≤C)
    (hc : ∀ q,Continuous (Ψ q)) (hb : ∀ q y,|Ψ q y|≤C) :
    Tendsto (fun n => ∫ ω,Ψ (markedInducedShape (Q n ω) (m n ω) r)
      (markedInducedLabels (Q n ω) (m n ω) r (x n ω)) ∂μ) atTop
      (𝓝 (∫ ω,Ψ (markedInducedShape (Q₀ ω) (m₀ ω) r)
        (markedInducedLabels (Q₀ ω) (m₀ ω) r (x₀ ω)) ∂μ)) := by
  let Φ (q : BondShape) (y : FiberIndex q→ℝ) (σ : FiberIndex q→Bool) :=
    Ψ (markedInducedShape q σ r) (markedInducedLabels q σ r y)
  exact hjoint Φ C hC (fun q σ => (hc _).comp (continuous_marked_induced_labels q σ r)) (fun q y σ => hb _ _)
end MakWindow
