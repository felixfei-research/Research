import MakPhysicalNestedWindows
import MakSampledMain
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

namespace SampledNetworkView
variable {V E : Type*} [DecidableEq V] [DecidableEq E] (X : SampledNetworkView Ω V E)
noncomputable def CutChart.weaken {r R S : ℕ} {ω : Ω} (A : X.CutChart R S ω) (h : r≤R) :
    X.CutChart r S ω :=
  ⟨A.A,A.oIn,fun j hj x hx => A.reachInside j (hj.trans h) x hx,A.marks,A.adjMark,A.adjBase⟩
end SampledNetworkView

/-- Joint test of a fixed underlying cost window (with its own actual
marks) and the entire labelled sampled ball. All paired limits below are
at finite cut; the unrestricted pairing is not a hypothesis. -/
theorem full_sampled_ball_with_window
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V E : ℕ→Type*} {V₀ E₀ : Type*}
    [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀]
    (X : ∀ n,SampledNetworkView Ω (V n) (E n)) (Y : SampledNetworkView Ω V₀ E₀)
    (r a : ℕ) (A : ∀ S n ω,(X n).CutChart r S ω) (B : ∀ S ω,Y.CutChart r S ω)
    (P : ℕ→Ω→BondShape) (P₀ : Ω→BondShape)
    (m : ∀ n ω,FiberIndex (P n ω)→Bool) (m₀ : ∀ ω,FiberIndex (P₀ ω)→Bool)
    (hbad : ∀ n j a S,MeasurableSet {ω | (X n).bad j a S ω})
    (hbad₀ : ∀ j a S,MeasurableSet {ω | Y.bad j a S ω})
    (hstep : ∀ j a δ,0<δ → ∃ S≥a,μ {ω | Y.bad j a S ω}≤δ ∧
       ∀ᶠ n in atTop,μ {ω | (X n).bad j a S ω}≤δ)
    (Ψ : (U P : BondShape)→(FiberIndex U→ℝ)→(FiberIndex P→ℝ)→(FiberIndex P→Bool)→ℝ)
    (C : ℝ) (hC : 0≤C) (hB : ∀ U P x y σ,|Ψ U P x y σ|≤C) :
    let full n ω := Ψ ((X n).shape r ω) (P n ω) (fun i => (X n).pairCost ω i.val)
      (fun i => (X n).pairCost ω i.val) (m n ω)
    let full₀ ω := Ψ (Y.shape r ω) (P₀ ω) (fun i => Y.pairCost ω i.val)
      (fun i => Y.pairCost ω i.val) (m₀ ω)
    let cut S n ω := (A S n ω).test (X n) (fun U x => Ψ U (P n ω) x
      (fun i => (X n).pairCost ω i.val) (m n ω))
    let cut₀ S ω := (B S ω).test Y (fun U x => Ψ U (P₀ ω) x
      (fun i => Y.pairCost ω i.val) (m₀ ω))
    (∀ n,Measurable (full n)) → Measurable full₀ →
    (∀ S n,Measurable (cut S n)) → (∀ S,Measurable (cut₀ S)) →
    (∀ S≥a,Tendsto (fun n => ∫ ω,cut S n ω ∂μ) atTop (𝓝 (∫ ω,cut₀ S ω ∂μ))) →
      Tendsto (fun n => ∫ ω,full n ω ∂μ) atTop (𝓝 (∫ ω,full₀ ω ∂μ)) := by
  classical
  dsimp only
  intro hM hM₀ hW hW₀ hLim
  let full n ω := Ψ ((X n).shape r ω) (P n ω) (fun i => (X n).pairCost ω i.val)
    (fun i => (X n).pairCost ω i.val) (m n ω)
  let full₀ ω := Ψ (Y.shape r ω) (P₀ ω) (fun i => Y.pairCost ω i.val)
    (fun i => Y.pairCost ω i.val) (m₀ ω)
  let cut S n ω := (A S n ω).test (X n) (fun U x => Ψ U (P n ω) x (fun i => (X n).pairCost ω i.val) (m n ω))
  let cut₀ S ω := (B S ω).test Y (fun U x => Ψ U (P₀ ω) x (fun i => Y.pairCost ω i.val) (m₀ ω))
  have hi (f : Ω→ℝ) (hf : Measurable f) (hb : ∀ ω,|f ω|≤C) : Integrable f μ :=
    (integrable_const C).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  apply remove_sampled_ball_cost_cutoff μ full full₀ (fun S => cut (max a S)) (fun S => cut₀ (max a S))
    C hC (fun n => hi _ (hM n) (fun _ => hB _ _ _ _ _)) (hi _ hM₀ (fun _ => hB _ _ _ _ _))
    (fun S n => hi _ (hW _ n) (fun _ => hB _ _ _ _ _)) (fun S => hi _ (hW₀ _) (fun _ => hB _ _ _ _ _))
    (fun _ _ => hB _ _ _ _ _) (fun _ => hB _ _ _ _ _) (fun _ _ _ => hB _ _ _ _ _) (fun _ _ => hB _ _ _ _ _)
    (fun S => hLim _ (le_max_left a S))
  intro δ hδ
  obtain ⟨s,h0,hs,h₀,hn⟩ := choose_nested_cost_thresholds μ
    (fun n j a S => {ω | (X n).bad j a S ω}) (fun j a S => {ω | Y.bad j a S ω}) hstep a (r+1) δ hδ
  have hMax : max a (s (r+1))=s (r+1) := max_eq_right (h0 ▸ hs (Nat.zero_le _))
  refine ⟨s (r+1),
      ⋃ j : {j // j<r+1}, {ω | Y.bad j.val (s j.val) (s (j.val+1)) ω},
      fun n => ⋃ j : {j // j<r+1}, {ω | (X n).bad j.val (s j.val) (s (j.val+1)) ω},
      MeasurableSet.iUnion (fun _ => hbad₀ _ _ _),h₀,?_,?_⟩
  · intro ω hω
    rw [hMax]
    refine Y.cut_test_agrees r s hs ω (B (s (r+1)) ω) (fun U x => Ψ U (P₀ ω) x (fun i => Y.pairCost ω i.val) (m₀ ω)) ?_
    intro j hj h
    exact hω (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
  · filter_upwards [hn] with n hμ
    refine ⟨MeasurableSet.iUnion (fun _ => hbad _ _ _ _),hμ,?_⟩
    intro ω hω
    rw [hMax]
    refine (X n).cut_test_agrees r s hs ω (A (s (r+1)) n ω) (fun U x => Ψ U (P n ω) x (fun i => (X n).pairCost ω i.val) (m n ω)) ?_
    intro j hj h
    exact hω (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)

end MakWindow
