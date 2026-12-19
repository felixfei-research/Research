import MakMeasurablePairTest
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω]
set_option maxHeartbeats 950000

/-- Exact smaller-window observation simultaneously with the larger
unrestricted sampled ball, from the proved two-finite-window and
marked-root-tail interfaces. The smaller marks are the same physical
tree/forest edge marks, read over a smaller observation, not resampled. -/
theorem actual_full_sampled_ball_and_window
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n,Ω→Sym2 (vertexAt n)→ℝ) (o : ∀ n,Ω→vertexAt n) (b : ℕ→ℝ)
    (T : ∀ n,Ω→SimpleGraph (vertexAt n)) (e : ∀ n,Ω→finiteRelabel n)
    (he : ∀ n ω,e n ω (o n ω)=[])
    (g : Ω→PWVertex→ℕ→ℝ) (b₀ : ℝ)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (g ω) (v,k))))
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (m : Ω→PWEdge→Bool) (a : ℝ) (h r a' : ℕ) (ha : a≤a') :
    let X := finiteSampledView c o b T e he
    let Y := pwitSampledView g b₀ hs m
    let P n := finiteUnderlying c o e a h n
    let P₀ := pwitUnderlying g arr a h
    let Q S n := finiteSampledWindow c o e (max r h) S n
    let Q₀ S := pwitSampledWindow g arr (max r h) S
    let mₛ n ω := finiteUnderlyingMark c o e T a h n ω
    let mₛ₀ ω := pwitWindowMark m (P₀ ω) ω
    let mₙ q S n := finiteWindowMark c o T e q (max r h) S n
    (∀ n,SampledPrimitiveMeas (X n)) → SampledPrimitiveMeas Y →
    (∀ n,Measurable (P n)) → Measurable P₀ →
    (∀ S n,Measurable (Q S n)) → (∀ S,Measurable (Q₀ S)) →
    (∀ n q i,Measurable (fun ω => treeMark (T n) ω
      (completeFiberEdge (completeCostPatch (c n ω) a h (o n ω)) (e n ω) (o n ω) (i : FiberIndex q).val))) →
    (∀ q S n i,Measurable (fun ω => mₙ q S n ω i)) →
    (∀ j a δ,0<δ → ∃ S≥a, μ {ω | Y.bad j a S ω}≤δ ∧
      ∀ᶠ n in atTop,μ {ω | (X n).bad j a S ω}≤δ) →
    (∀ S≥a',∀
      (Φ : (q : BondShape)→BondShape→(FiberIndex q→ℝ)→(FiberIndex q→Bool)→ℝ) C,
      0≤C → (∀ q p σ,Continuous (fun y => Φ q p y σ)) → (∀ q p y σ,|Φ q p y σ|≤C) →
      Tendsto (fun n => ∫ ω,Φ (Q S n ω) (P n ω) (fun i => (X n).pairCost ω i.val) (mₙ (Q S n ω) S n ω) ∂μ)
        atTop (𝓝 (∫ ω,Φ (Q₀ S ω) (P₀ ω) (fun i => Y.pairCost ω i.val)
          (pwitWindowMark m (Q₀ S ω) ω) ∂μ))) →
    ∀ (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
      (C : ℝ),0≤C → (∀ U P σ,Continuous (fun z : (FiberIndex U→ℝ)×(FiberIndex P→ℝ) => Ψ U P z.1 z.2 σ)) →
      (∀ U P x y σ,|Ψ U P x y σ|≤C) →
      Tendsto (fun n => ∫ ω,Ψ ((X n).shape r ω) (P n ω) (fun i => (X n).pairCost ω i.val)
        (fun i => (X n).pairCost ω i.val) (mₛ n ω) ∂μ) atTop
        (𝓝 (∫ ω,Ψ (Y.shape r ω) (P₀ ω) (fun i => Y.pairCost ω i.val)
          (fun i => Y.pairCost ω i.val) (mₛ₀ ω) ∂μ)) := by
  classical
  dsimp only
  intro hX hY hP hP₀ hQ hQ₀ hsmall hbig hStep hJoint Ψ C hC hΨ hBound
  let X := finiteSampledView c o b T e he
  let Y := pwitSampledView g b₀ hs m
  let P n := finiteUnderlying c o e a h n
  let P₀ := pwitUnderlying g arr a h
  let Q S n := finiteSampledWindow c o e (max r h) S n
  let Q₀ S := pwitSampledWindow g arr (max r h) S
  let mₛ (q : BondShape) n ω (i : FiberIndex q) :=
    treeMark (T n) ω (completeFiberEdge (completeCostPatch (c n ω) a h (o n ω)) (e n ω) (o n ω) i.val)
  let mₛ₀ (q : BondShape) ω := pwitWindowMark m q ω
  let mₙ q S n := finiteWindowMark c o T e q (max r h) S n
  let A S n ω := (finiteSampledCutChart c o b T e he (max r h) S n ω).weaken
    (X n) (le_max_left r h)
  let B S ω := (pwitSampledCutChart g b₀ hs arr m (max r h) S ω).weaken
    Y (le_max_left r h)
  let Φ := pairedSampledTest r Ψ
  have co (S n ω) (hS : a'≤S) : (A S n ω).test (X n) (fun U x => Ψ U (P n ω) x
      (fun i => (X n).pairCost ω i.val) (mₛ (P n ω) n ω)) =
        Φ (Q S n ω) (P n ω) (fun i => (X n).pairCost ω i.val) (mₙ (Q S n ω) S n ω) :=
    (actual_finite_pair_cut_test c o e T b he a h r (max r h) S n
      (ha.trans (Nat.cast_le.mpr hS)) (le_max_left _ _) (le_max_right _ _) ω Ψ).symm
  have co₀ (S ω) (hS : a'≤S) : (B S ω).test Y (fun U x => Ψ U (P₀ ω) x
      (fun i => Y.pairCost ω i.val) (mₛ₀ (P₀ ω) ω)) =
        Φ (Q₀ S ω) (P₀ ω) (fun i => Y.pairCost ω i.val) (pwitWindowMark m (Q₀ S ω) ω) :=
    (actual_pwit_pair_cut_test g b₀ hs arr m a h r (max r h) S
      (ha.trans (Nat.cast_le.mpr hS)) (le_max_left _ _) (le_max_right _ _) ω Ψ).symm
  have h₀M (q i) : Measurable (fun ω => pwitWindowMark m q ω i) := hY.mark _
  have hFull (n) : Measurable (fun ω => Ψ ((X n).shape r ω) (P n ω)
      (fun i => (X n).pairCost ω i.val) (fun i => (X n).pairCost ω i.val) (mₛ (P n ω) n ω)) :=
    measurable_original_paired_test ((X n).shape r) (P n)
      (measurable_physicalSampledShape (X n).o _ (X n).code (hX n).code (hX n).root
        (sampled_adj_measurable (X n).N (X n).marks (hX n).head (hX n).tail (hX n).mark) r)
      (hP n) (X n).pairCost (hX n).pairCost (fun q => mₛ q n) (hsmall n) Ψ hΨ
  have hFull₀ : Measurable (fun ω => Ψ (Y.shape r ω) (P₀ ω)
      (fun i => Y.pairCost ω i.val) (fun i => Y.pairCost ω i.val) (mₛ₀ (P₀ ω) ω)) :=
    measurable_original_paired_test (Y.shape r) P₀
      (measurable_physicalSampledShape Y.o _ Y.code hY.code hY.root
        (sampled_adj_measurable Y.N Y.marks hY.head hY.tail hY.mark) r)
      hP₀ Y.pairCost hY.pairCost mₛ₀ h₀M Ψ hΨ
  refine full_sampled_ball_with_window μ X Y r a' A B P P₀ (fun n ω => mₛ (P n ω) n ω)
    (fun ω => mₛ₀ (P₀ ω) ω) (fun n => (hX n).bad_meas) hY.bad_meas hStep Ψ C hC hBound
    hFull hFull₀ ?_ ?_ ?_
  · intro S n
    exact measurable_raw_paired_cut_test (Q S n) (P n) (hQ S n) (hP n)
      (X n).pairCost (hX n).pairCost (fun q => mₙ q S n) (fun q => hbig q S n)
      (fun q => mₛ q n) (hsmall n) r Ψ hΨ
  · intro S
    exact measurable_raw_paired_cut_test (Q₀ S) P₀ (hQ₀ S) hP₀ Y.pairCost hY.pairCost mₛ₀ h₀M
      mₛ₀ h₀M r Ψ hΨ
  · intro S hS
    have H := hJoint S hS Φ C hC (paired_sampled_test_continuous r Ψ hΨ) (by
      intro q p y σ
      exact hBound _ _ _ _ _)
    simpa only [co S _ _ hS,co₀ S _ hS] using H

#print axioms actual_full_sampled_ball_and_window
end MakWindow
