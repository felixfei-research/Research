import MakPhysicalSampleShape
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A network, cost labels and actual sampled marks. The physical graph is
not defined by the finite observed chart. -/
structure SampledNetworkView (Ω V E : Type*) [DecidableEq V] [DecidableEq E] where
  N : Ω→Network V E
  label : Ω→E→ℝ
  marks : Ω→E→Bool
  o : Ω→V
  code : Ω→V↪PWVertex
  codeRoot : ∀ ω,code ω (o ω)=[]
  pairCost : Ω→(PWVertex×PWVertex)→ℝ

namespace SampledNetworkView
variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (X : SampledNetworkView Ω V E)

noncomputable def shape (r : ℕ) (ω : Ω) : BondShape :=
  physicalSampledShape (sampledAdj (X.N ω) (X.marks ω)) (X.o ω) (X.code ω) r

def bad (j a s : ℕ) (ω : Ω) : Prop :=
  ∃ x,Near (costAdj (X.N ω) (X.label ω) a) (X.o ω) j x ∧
    ∃ f,((X.N ω).head f=x ∨ (X.N ω).tail f=x) ∧ X.marks ω f=true ∧ s<X.label ω f

noncomputable def test (r : ℕ) (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (ω : Ω) : ℝ :=
  Ψ (X.shape r ω) (fun i => X.pairCost ω i.val)

/-- The chart properties fall into the actual unmarked ball, actual marked
adjacency, and literal cost reads. They do not assume agreement of full
sampled balls or convergence. -/
structure CutChart (r S : ℕ) (ω : Ω) where
  A : CostPatch V
  oIn : X.o ω∈A.vertices
  reachInside : ∀ j≤r,∀ x,Near (sampledCutAdj (X.N ω) (X.label ω) (X.marks ω) S) (X.o ω) j x→x∈A.vertices
  marks : FiberIndex (chartBondPairs A (X.code ω))→Bool
  adjMark : ∀ x∈A.vertices,∀ y∈A.vertices,
    markedChartAdj (chartBondPairs A (X.code ω)) marks (X.code ω x) (X.code ω y) ↔
      sampledCutAdj (X.N ω) (X.label ω) (X.marks ω) S x y
  adjBase : ∀ x y, sampledCutAdj (X.N ω) (X.label ω) (X.marks ω) S x y→A.adjacent x y

noncomputable def CutChart.test {r S : ℕ} {ω : Ω} (V : X.CutChart r S ω)
    (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) : ℝ :=
  Ψ (markedInducedShape (chartBondPairs V.A (X.code ω)) V.marks r) (fun i => X.pairCost ω i.val)

/-- Good-event equality is proved for the true marked graph and the
actual finite chart, including each retained edge's label. -/
theorem cut_test_agrees (r : ℕ) (s : ℕ→ℕ) (hs : Monotone s) (ω : Ω)
    (V : X.CutChart r (s (r+1)) ω) (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ)
    (hGood : ∀ j<r+1,¬X.bad j (s j) (s (j+1)) ω) :
    X.test r Ψ ω = V.test X Ψ := by
  classical
  have hS : Monotone (fun j => (s j:ℝ)) := fun _ _ h => Nat.cast_le.mpr (hs h)
  have hg : ∀ j<r+1,∀ v,Near (costAdj (X.N ω) (X.label ω) (s j)) (X.o ω) j v →
      ∀ f,((X.N ω).head f=v ∨ (X.N ω).tail f=v) → X.marks ω f=true → X.label ω f≤s (j+1) := by
    intro j hj v hv f hf hm
    exact le_of_not_gt fun hl => hGood j hj ⟨v,hv,f,hf,hm,hl⟩
  obtain ⟨hReach,hInc⟩ :=
    sampled_induced_labelled_ball (X.N ω) (X.label ω) (X.marks ω) (X.o ω) _ hS r hg
  have hEq := physical_sampled_shape_exact V.A (X.code ω) (X.o ω) (X.codeRoot ω) V.oIn r
    (sampledAdj (X.N ω) (X.marks ω)) (sampledCutAdj (X.N ω) (X.label ω) (X.marks ω) (s (r+1)))
    V.reachInside V.marks V.adjMark V.adjBase hReach (by
      intro a ha c
      constructor
      · rintro ⟨f,hf,hm⟩
        have hIn := hf.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.2)
        exact ⟨f,hf,hm,hInc a ha f hIn hm⟩
      · rintro ⟨f,hf,hm,_⟩
        exact ⟨f,hf,hm⟩)
  unfold test CutChart.test shape
  exact congrArg (fun Q => Ψ Q (fun i => X.pairCost ω i.val)) hEq
end SampledNetworkView

/-- The comparison bridge for the original unrestricted sampled object.
The only probabilistic comparison inputs are the actual one-step visible
root-tail errors at fixed previous window and the proven finite-window
test limits. The full-ball equality is derived using true sampled paths. -/
theorem full_sampled_ball_tests
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V E : ℕ→Type*} {V₀ E₀ : Type*}
    [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀]
    (X : ∀ n,SampledNetworkView Ω (V n) (E n)) (Y : SampledNetworkView Ω V₀ E₀)
    (r : ℕ)
    (A : ∀ S n ω,(X n).CutChart r S ω) (B : ∀ S ω,Y.CutChart r S ω)
    (hbad : ∀ n j a S,MeasurableSet {ω | (X n).bad j a S ω})
    (hbad₀ : ∀ j a S,MeasurableSet {ω | Y.bad j a S ω})
    (hstep : ∀ j a δ,0<δ → ∃ S≥a,μ {ω | Y.bad j a S ω}≤δ ∧
       ∀ᶠ n in atTop,μ {ω | (X n).bad j a S ω}≤δ)
    (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ Q y,|Ψ Q y|≤C)
    (hm : ∀ n,Measurable ((X n).test r Ψ)) (hm₀ : Measurable (Y.test r Ψ))
    (hw : ∀ S n,Measurable (fun ω => (A S n ω).test (X n) Ψ))
    (hw₀ : ∀ S,Measurable (fun ω => (B S ω).test Y Ψ))
    (hWin : ∀ S,Tendsto (fun n => ∫ ω,(A S n ω).test (X n) Ψ ∂μ) atTop
      (𝓝 (∫ ω,(B S ω).test Y Ψ ∂μ))) :
    Tendsto (fun n => ∫ ω,(X n).test r Ψ ω ∂μ) atTop (𝓝 (∫ ω,Y.test r Ψ ω ∂μ)) := by
  classical
  have hi (f : Ω→ℝ) (hf : Measurable f) (hb : ∀ ω,|f ω|≤C) : Integrable f μ :=
    (integrable_const C).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  apply remove_sampled_ball_cost_cutoff μ (fun n => (X n).test r Ψ) (Y.test r Ψ)
    (fun S n ω => (A S n ω).test (X n) Ψ) (fun S ω => (B S ω).test Y Ψ) C hC
    (fun n => hi _ (hm n) (fun _ => hB _ _)) (hi _ hm₀ (fun _ => hB _ _))
    (fun S n => hi _ (hw S n) (fun _ => hB _ _)) (fun S => hi _ (hw₀ S) (fun _ => hB _ _))
    (fun n ω => hB _ _) (fun ω => hB _ _) (fun S n ω => hB _ _) (fun S ω => hB _ _) hWin
  intro δ hδ
  obtain ⟨s,_,hs,h₀,hn⟩ := choose_nested_cost_thresholds μ
    (fun n j a S => {ω | (X n).bad j a S ω}) (fun j a S => {ω | Y.bad j a S ω}) hstep 0 (r+1) δ hδ
  refine ⟨s (r+1),
      ⋃ j : {j // j<r+1}, {ω | Y.bad j.val (s j.val) (s (j.val+1)) ω},
      fun n => ⋃ j : {j // j<r+1}, {ω | (X n).bad j.val (s j.val) (s (j.val+1)) ω},
      MeasurableSet.iUnion (fun _ => hbad₀ _ _ _),h₀,?_,?_⟩
  · intro ω hω
    apply Y.cut_test_agrees r s hs ω
    intro j hj h
    exact hω (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  · filter_upwards [hn] with n hμ
    refine ⟨MeasurableSet.iUnion (fun _ => hbad _ _ _ _),hμ,?_⟩
    intro ω hω
    apply (X n).cut_test_agrees r s hs ω
    intro j hj h
    exact hω (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)

#print axioms full_sampled_ball_tests
end MakWindow
