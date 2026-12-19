import MakSampledWindowJoin
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_shape_choice (Q : Ω→BondShape) (hQ : Measurable Q)
    (u : ∀ q : BondShape, Ω→ℝ) (hu : ∀ q,Measurable (u q)) :
    Measurable (fun ω => u (Q ω) ω) := by
  intro B hB
  have he : (fun ω => u (Q ω) ω) ⁻¹' B =
      ⋃ q : BondShape, ({ω | Q ω=q} ∩ (u q) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨Q ω,rfl,h⟩,fun ⟨q,h,hq⟩ => h ▸ hq⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => (hQ (measurableSet_singleton q)).inter (hu q hB)

theorem measurable_full_sampled_test
    {V E : Type*} [DecidableEq V] [DecidableEq E] [Countable V] [Countable E]
    (X : SampledNetworkView Ω V E) (r : ℕ)
    (hroot : ∀ x,MeasurableSet {ω | X.o ω=x}) (hcode : ∀ x z,MeasurableSet {ω | X.code ω x=z})
    (hh : ∀ f v,MeasurableSet {ω | (X.N ω).head f=v})
    (ht : ∀ f v,MeasurableSet {ω | (X.N ω).tail f=v})
    (hm : ∀ f,Measurable (fun ω => X.marks ω f))
    (hx : ∀ p,Measurable (fun ω => X.pairCost ω p))
    (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (hΨ : ∀ q,Continuous (Ψ q)) :
    Measurable (X.test r Ψ) := by
  let U (q : BondShape) ω := Ψ q (fun i => X.pairCost ω i.val)
  have hmQ := measurable_physicalSampledShape X.o _ X.code hcode hroot
      (sampled_adj_measurable X.N X.marks hh ht hm) r
  exact measurable_shape_choice (X.shape r) hmQ U (fun q => (hΨ q).measurable.comp
    (measurable_pi_lambda _ (fun i => hx i.val)))

theorem measurable_sampled_cut_test
    {V E : Type*} [DecidableEq V] [DecidableEq E]
    (X : SampledNetworkView Ω V E) (r S : ℕ) (A : ∀ ω,X.CutChart r S ω)
    (hQ : Measurable (fun ω => chartBondPairs (A ω).A (X.code ω)))
    (m : (q : BondShape)→Ω→FiberIndex q→Bool) (hm : ∀ q i,Measurable (fun ω => m q ω i))
    (hmRead : ∀ ω,m (chartBondPairs (A ω).A (X.code ω)) ω=(A ω).marks)
    (hx : ∀ p,Measurable (fun ω => X.pairCost ω p))
    (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (hΨ : ∀ q,Continuous (Ψ q)) :
    Measurable (fun ω => (A ω).test X Ψ) := by
  classical
  let Q ω := chartBondPairs (A ω).A (X.code ω)
  let U (q : BondShape) ω := Ψ (markedInducedShape q (m q ω) r) (fun i => X.pairCost ω i.val)
  have he : (fun ω => (A ω).test X Ψ)=(fun ω => U (Q ω) ω) := by
    funext ω
    dsimp only [SampledNetworkView.CutChart.test,U,Q]
    rw [hmRead]
  rw [he]
  apply measurable_shape_choice Q hQ U
  intro q
  exact measurable_chosen_row (fun ω (σ : FiberIndex q→Bool) =>
      Ψ (markedInducedShape q σ r) (fun i => X.pairCost ω i.val)) (m q)
    (fun σ => (hΨ _).measurable.comp (measurable_pi_lambda _ (fun i => hx i.val)))
    (fun σ => (measurable_pi_lambda _ (hm q)) (measurableSet_singleton σ))

/-- Alias for the exact already proved labelled-window conclusion.
The same physical label functions are used for the full and cut states. -/
def physicalJointWindowLimits {V E : ℕ→Type*} {V₀ E₀ : Type*}
    [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀]
    (μ : Measure Ω) (X : ∀ n,SampledNetworkView Ω (V n) (E n)) (Y : SampledNetworkView Ω V₀ E₀)
    (A : ∀ r S n ω,(X n).CutChart r S ω) (B : ∀ r S ω,Y.CutChart r S ω) : Prop :=
  ∀ r S
    (Φ : (q : BondShape)→(FiberIndex q→ℝ)→(FiberIndex q→Bool)→ℝ) C,0≤C →
    (∀ q σ,Continuous (fun y => Φ q y σ)) → (∀ q y σ,|Φ q y σ|≤C) →
    Tendsto (fun n => ∫ ω,Φ (chartBondPairs (A r S n ω).A ((X n).code ω))
      (fun i => (X n).pairCost ω i.val) (A r S n ω).marks ∂μ) atTop
      (𝓝 (∫ ω,Φ (chartBondPairs (B r S ω).A (Y.code ω))
        (fun i => Y.pairCost ω i.val) (B r S ω).marks ∂μ))

theorem sampled_cut_test_of_physical_joint
    {V E : ℕ→Type*} {V₀ E₀ : Type*}
    [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀]
    (μ : Measure Ω) (X : ∀ n,SampledNetworkView Ω (V n) (E n)) (Y : SampledNetworkView Ω V₀ E₀)
    (A : ∀ r S n ω,(X n).CutChart r S ω) (B : ∀ r S ω,Y.CutChart r S ω)
    (h : physicalJointWindowLimits μ X Y A B) (r S : ℕ)
    (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ) (C : ℝ) (hC : 0≤C)
    (hΨ : ∀ q,Continuous (Ψ q)) (hB : ∀ q y,|Ψ q y|≤C) :
    Tendsto (fun n => ∫ ω,(A r S n ω).test (X n) Ψ ∂μ) atTop (𝓝 (∫ ω,(B r S ω).test Y Ψ ∂μ)) := by
  let Φ (q : BondShape) (y : FiberIndex q→ℝ) (σ : FiberIndex q→Bool) :=
    Ψ (markedInducedShape q σ r) (markedInducedLabels q σ r y)
  exact h r S Φ C hC (fun q σ => (hΨ _).comp (continuous_marked_induced_labels q σ r)) (fun q y σ => hB _ _)

end MakWindow
