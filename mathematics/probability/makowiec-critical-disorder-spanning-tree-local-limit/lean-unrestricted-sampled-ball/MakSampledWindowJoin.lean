import MakMeasurableSampledBall
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual mark-visible cost-box tail is obtained from root tails,
doubled unmarked window tightness, and explicit marked MTP only. -/
theorem sampled_model_one_step
    (μ : Measure Ω) {V E : ℕ→Type*} {V₀ E₀ : Type*}
    [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀]
    (X : ∀ n,SampledNetworkView Ω (V n) (E n)) (Y : SampledNetworkView Ω V₀ E₀)
    (B B₂ : ∀ (n j a : ℕ),Ω→V n→Finset (V n)) (B₀ B₂₀ : ℕ→ℕ→Ω→V₀→Finset V₀)
    (hWin : ∀ n j a ω x,x∈B n j a ω ((X n).o ω) ↔
      Near (costAdj ((X n).N ω) ((X n).label ω) a) ((X n).o ω) j x)
    (hWin₀ : ∀ j a ω x,x∈B₀ j a ω (Y.o ω) ↔
      Near (costAdj (Y.N ω) (Y.label ω) a) (Y.o ω) j x)
    (hM : ∀ n j a,MarkedWindowTransport μ (X n).o (B n j a) (B₂ n j a) (X n).rootBad)
    (hM₀ : ∀ j a,MarkedWindowTransport μ Y.o (B₀ j a) (B₂₀ j a) Y.rootBad)
    (ht : ∀ j a δ,0<δ → ∃ M, μ {ω | M<(B₂₀ j a ω (Y.o ω)).card}≤δ ∧
      ∀ᶠ n in atTop, μ {ω | M<(B₂ n j a ω ((X n).o ω)).card}≤δ)
    (hFin : ∀ δ>0,∀ᶠ S in atTop,∀ᶠ n in atTop,μ {ω | (X n).rootBad S ω ((X n).o ω)}≤δ)
    (hInf : Tendsto (fun S => μ {ω | Y.rootBad S ω (Y.o ω)}) atTop (𝓝 0)) :
    ∀ j a δ,0<δ → ∃ S≥a,μ {ω | Y.bad j a S ω}≤δ ∧
      ∀ᶠ n in atTop,μ {ω | (X n).bad j a S ω}≤δ := by
  intro j a δ hδ
  have he (n S : ℕ) : {ω | (X n).bad j a S ω} =
      {ω | ∃ y∈B n j a ω ((X n).o ω),(X n).rootBad S ω y} := by
    ext ω
    unfold SampledNetworkView.bad SampledNetworkView.rootBad
    simp_rw [hWin]
  have he₀ (S : ℕ) : {ω | Y.bad j a S ω} =
      {ω | ∃ y∈B₀ j a ω (Y.o ω),Y.rootBad S ω y} := by
    ext ω
    unfold SampledNetworkView.bad SampledNetworkView.rootBad
    simp_rw [hWin₀]
  simpa only [he,he₀] using choose_visible_marked_cost_cut μ (fun n => (X n).o)
    (fun n => B n j a) (fun n => B₂ n j a) Y.o (B₀ j a) (B₂₀ j a)
    (fun n => (X n).rootBad) Y.rootBad (fun n => hM n j a) (hM₀ j a) (ht j a)
    hFin hInf a δ hδ

end MakWindow
