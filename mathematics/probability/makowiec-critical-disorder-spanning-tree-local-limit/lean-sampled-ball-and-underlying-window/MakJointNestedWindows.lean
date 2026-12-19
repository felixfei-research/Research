import MakNestedChartShapes
open MeasureTheory Filter Finset Set
open scoped Topology
namespace MakWindow
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩

/-- Use a single stream of conditional inclusion/absence probabilities on
the larger-window fiber. The smaller-window shape is an environmental
observable, not a second draw of the forest marks. -/
theorem joint_nested_windows
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q P : ℕ→Ω→BondShape) (Q₀ P₀ : Ω→BondShape)
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (env₀ : {m : MeasurableSpace Ω // m≤mΩ})
    (hQ : ∀ n q,@MeasurableSet Ω (env n).val {ω | Q n ω=q})
    (hP : ∀ n p,@MeasurableSet Ω (env n).val {ω | P n ω=p})
    (hQ₀ : ∀ q,@MeasurableSet Ω env₀.val {ω | Q₀ ω=q})
    (hP₀ : ∀ p,@MeasurableSet Ω env₀.val {ω | P₀ ω=p})
    (hS : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,Q n ω=Q₀ ω ∧ P n ω=P₀ ω)
    (x : (q : BondShape)→ℕ→Ω→FiberIndex q→ℝ) (x₀ : (q : BondShape)→Ω→FiberIndex q→ℝ)
    (hx : ∀ q n,@Measurable Ω (FiberIndex q→ℝ) (env n).val _ (x q n))
    (hx₀ : ∀ q,@Measurable Ω (FiberIndex q→ℝ) env₀.val _ (x₀ q))
    (hX : ∀ q,∀ᵐ ω ∂μ,Q₀ ω=q→Tendsto (fun n => x q n ω) atTop (𝓝 (x₀ q ω)))
    (g : (q : BondShape)→ℕ→Ω→FiberIndex q→Bool) (g₀ : (q : BondShape)→Ω→FiberIndex q→Bool)
    (hg : ∀ q n i,Measurable (fun ω => g q n ω i))
    (hg₀ : ∀ q i,Measurable (fun ω => g₀ q ω i))
    (Φ : (q : BondShape)→BondShape→(FiberIndex q→ℝ)→(FiberIndex q→Bool)→ℝ)
    (hΦ : ∀ q p σ,Continuous (fun y => Φ q p y σ))
    (C : ℝ) (hC : 0≤C) (hB : ∀ q p y σ,|Φ q p y σ|≤C)
    (hPattern : ∀ q (f : ℕ→Ω→ℝ) (f₀ : Ω→ℝ),
      (∀ n,@Measurable Ω ℝ (env n).val _ (f n)) → @Measurable Ω ℝ env₀.val _ f₀ →
      (∀ n ω,|f n ω|≤C) → (∀ ω,|f₀ ω|≤C) →
      (∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω))) →
      ∀ A D : Finset (FiberIndex q), Tendsto (fun n => ∫ ω,
        f n ω*oneIf (includes (g q n) A ω ∧ absent (g q n) D ω) ∂μ) atTop
        (𝓝 (∫ ω,f₀ ω*oneIf (includes (g₀ q) A ω ∧ absent (g₀ q) D ω) ∂μ))) :
    Tendsto (fun n => ∫ ω,Φ (Q n ω) (P n ω) (x (Q n ω) n ω) (g (Q n ω) n ω) ∂μ)
      atTop (𝓝 (∫ ω,Φ (Q₀ ω) (P₀ ω) (x₀ (Q₀ ω) ω) (g₀ (Q₀ ω) ω) ∂μ)) := by
  classical
  let S n ω := (Q n ω,P n ω)
  let S₀ ω := (Q₀ ω,P₀ ω)
  have hMq (n) : Measurable (Q n) := by
    apply measurable_to_countable'
    intro j
    exact (env n).property _ (hQ n j)
  have hMp (n) : Measurable (P n) := by
    apply measurable_to_countable'
    intro j
    exact (env n).property _ (hP n j)
  have hMq₀ : Measurable Q₀ := by
    apply measurable_to_countable'
    intro j
    exact env₀.property _ (hQ₀ j)
  have hMp₀ : Measurable P₀ := by
    apply measurable_to_countable'
    intro j
    exact env₀.property _ (hP₀ j)
  have hSM (n) : Measurable (S n) := (hMq n).prodMk (hMp n)
  have hSM₀ : Measurable S₀ := hMq₀.prodMk hMp₀
  have hEq : ∀ᵐ ω ∂μ,∀ᶠ n in atTop,S n ω=S₀ ω :=
    hS.mono fun ω hω => hω.mono fun n hn => Prod.ext hn.1 hn.2
  let U (j : BondShape×BondShape) n ω := Φ j.1 j.2 (x j.1 n ω) (g j.1 n ω)
  let U₀ (j : BondShape×BondShape) ω := Φ j.1 j.2 (x₀ j.1 ω) (g₀ j.1 ω)
  have hU (j) (n) : Measurable (U j n) :=
    measurable_chosen_row (fun ω σ => Φ j.1 j.2 (x j.1 n ω) σ) (g j.1 n)
      (fun σ => (hΦ _ _ σ).measurable.comp ((hx j.1 n).mono (env n).property le_rfl))
      (fun σ => (measurable_pi_lambda _ (hg j.1 n)) (measurableSet_singleton σ))
  have hU₀ (j) : Measurable (U₀ j) :=
    measurable_chosen_row (fun ω σ => Φ j.1 j.2 (x₀ j.1 ω) σ) (g₀ j.1)
      (fun σ => (hΦ _ _ σ).measurable.comp ((hx₀ j.1).mono env₀.property le_rfl))
      (fun σ => (measurable_pi_lambda _ (hg₀ j.1)) (measurableSet_singleton σ))
  change Tendsto (fun n => ∫ ω,U (S n ω) n ω ∂μ) atTop (𝓝 (∫ ω,U₀ (S₀ ω) ω ∂μ))
  apply labelled_shape_observation S S₀ hSM hSM₀ hEq U U₀ hU hU₀ C hC
    (fun _ _ _ => hB _ _ _ _) (fun _ _ => hB _ _ _ _)
  intro j
  have hn (n) : @MeasurableSet Ω (env n).val {ω | S n ω=j} := by
    have he : {ω | S n ω=j}={ω | Q n ω=j.1} ∩ {ω | P n ω=j.2} := by
      ext ω; simp [S,Prod.ext_iff]
    rw [he]
    exact (hQ n j.1).inter (hP n j.2)
  have hn₀ : @MeasurableSet Ω env₀.val {ω | S₀ ω=j} := by
    have he : {ω | S₀ ω=j}={ω | Q₀ ω=j.1} ∩ {ω | P₀ ω=j.2} := by
      ext ω; simp [S₀,Prod.ext_iff]
    rw [he]
    exact (hQ₀ j.1).inter (hP₀ j.2)
  refine labelled_fiber_test (g j.1) (g₀ j.1) (hg j.1) (hg₀ j.1)
    (fun n => {ω | S n ω=j}) {ω | S₀ ω=j} (x j.1) (x₀ j.1) env env₀ hn hn₀
    (hx j.1) (hx₀ j.1) ?_ ?_ (Φ j.1 j.2) (hΦ j.1 j.2) C hC (hB j.1 j.2) (hPattern j.1)
  · filter_upwards [hEq] with ω hω
    exact hω.mono fun n hn => by simp [hn]
  · filter_upwards [hX j.1] with ω hω hs
    exact hω (congrArg Prod.fst hs)
end MakWindow
