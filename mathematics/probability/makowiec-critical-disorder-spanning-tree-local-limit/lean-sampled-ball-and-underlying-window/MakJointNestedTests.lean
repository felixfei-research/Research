import MakJointNestedWindows
open MeasureTheory Filter Finset Set
open scoped Topology
namespace MakWindow

noncomputable def restrictChartVector {A : Type*} (default : A) (P Q : BondShape)
    (x : FiberIndex Q→A) (i : FiberIndex P) : A := by
  classical
  exact if h : i.val∈Q then x ⟨i.val,h⟩ else default

theorem restrict_chart_vector_read {A : Type*} (default : A) (P Q : BondShape)
    (x : FiberIndex Q→A) (i : FiberIndex P) (h : i.val∈Q) :
    restrictChartVector default P Q x i=x ⟨i.val,h⟩ := by
  unfold restrictChartVector
  exact dif_pos h

theorem continuous_restrict_chart_labels (P Q : BondShape) :
    Continuous (restrictChartVector (0:ℝ) P Q) := by
  classical
  apply continuous_pi
  intro i
  by_cases h : i.val∈Q
  · simpa only [restrict_chart_vector_read (0:ℝ) P Q _ i h] using
      (continuous_apply (⟨i.val,h⟩ : FiberIndex Q))
  · have he : (fun x : FiberIndex Q→ℝ => restrictChartVector 0 P Q x i) = fun _ => 0 := by
      funext x
      unfold restrictChartVector
      exact dif_neg h
    rw [he]
    exact continuous_const

/-- Convert a test of the smaller underlying labelled window and the
cutoff sampled ball into a single larger-window test. No independent
second set of tree/forest indicators is introduced. -/
noncomputable def pairedSampledTest
    (r : ℕ)
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
    (Q P : BondShape) (x : FiberIndex Q→ℝ) (m : FiberIndex Q→Bool) : ℝ :=
    Ψ (markedInducedShape Q m r) P (markedInducedLabels Q m r x)
      (restrictChartVector 0 P Q x) (restrictChartVector false P Q m)

theorem paired_sampled_test_continuous
    (r : ℕ) (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
    (hΨ : ∀ U P σ,Continuous (fun z : (FiberIndex U→ℝ)×(FiberIndex P→ℝ) => Ψ U P z.1 z.2 σ))
    (Q P : BondShape) (m : FiberIndex Q→Bool) :
    Continuous (fun x => pairedSampledTest r Ψ Q P x m) :=
  (hΨ _ _ _).comp ((continuous_marked_induced_labels Q m r).prodMk (continuous_restrict_chart_labels P Q))

theorem finite_nested_projected_marks
    {V : Type*} [Fintype V] [DecidableEq V] (A B : CostPatch V) (e : V↪PWVertex)
    (o : V) (m : Sym2 V→Bool)
    (h : chartBondPairs A e⊆chartBondPairs B e) :
    restrictChartVector false (chartBondPairs A e) (chartBondPairs B e)
      (fun i => m (completeFiberEdge B e o i.val)) = fun i => m (completeFiberEdge A e o i.val) := by
  funext i
  rw [restrict_chart_vector_read false _ _ _ i (h i.property)]
  exact congrArg m (complete_nested_slots_agree B A e o i.val (h i.property) i.property)

theorem pwit_nested_projected_marks
    (P Q : BondShape) (m : PWEdge→Bool) (h : P⊆Q) :
    restrictChartVector false P Q (fun i => m (realPWITBond i.val)) =
        fun i => m (realPWITBond i.val) := by
  funext i
  rw [restrict_chart_vector_read false _ _ _ i (h i.property)]

theorem nested_projected_costs (P Q : BondShape) (c : (PWVertex×PWVertex)→ℝ) (h : P⊆Q) :
    restrictChartVector (0:ℝ) P Q (fun i => c i.val)=fun i => c i.val := by
  funext i
  rw [restrict_chart_vector_read (0:ℝ) _ _ _ i (h i.property)]

end MakWindow
