import MakWindowKernelAssembly
import MakCutoffTuning

open Filter MeasureTheory Set Finset
open scoped Topology ENNReal
namespace MakWindow
variable {Ω V I : Type*} [MeasurableSpace Ω] [DecidableEq V] [Fintype I]

structure WindowVisibility (μ : Measure Ω) (Q Q' : Ω→I→I→ℝ)
    (B B₂ : Ω→V→Finset V) (root : Ω→V) (endpoint : Ω→I→V)
    (err : Ω→V→ℝ≥0∞) : Prop where
  symm : ∀ ω x y,y∈B ω x → x∈B ω y
  via : ∀ ω x y,y∈B ω x → B ω y ⊆ B₂ ω x
  inside : ∀ ω i,endpoint ω i ∈ B ω (root ω)
  cs : ∀ ω i j,(Q ω i j-Q' ω i j)^2 ≤
    (Q ω i i-Q' ω i i)*(Q ω j j-Q' ω j j)
  diag : ∀ ω i,0≤Q ω i i-Q' ω i i
  incident : ∀ ω i,ENNReal.ofReal (Q ω i i-Q' ω i i) ≤ err ω (endpoint ω i)
  measurableErr : Measurable (fun ω => err ω (root ω))
  measurableWindow : ∀ t : ℝ,∀ M : ℕ,MeasurableSet
    {ω | (B₂ ω (root ω)).card≤M ∧ ∃ y∈B ω (root ω), ENNReal.ofReal t ≤ err ω y}
  massTransport : ∀ (t : ℝ) (M : ℕ),
    (∫⁻ ω, ∑' j, windowBadMass B B₂ (fun ω v => ENNReal.ofReal t ≤ err ω v) M ω (root ω) j ∂μ) =
    ∫⁻ ω, ∑' i, windowBadMass B B₂ (fun ω v => ENNReal.ofReal t ≤ err ω v) M ω i (root ω) ∂μ

theorem WindowVisibility.measure_bound {μ : Measure Ω} {Q Q' : Ω→I→I→ℝ}
    {B B₂ : Ω→V→Finset V} {root : Ω→V} {endpoint : Ω→I→V}
    {err : Ω→V→ℝ≥0∞} (h : WindowVisibility μ Q Q' B B₂ root endpoint err)
    (M : ℕ) {t : ℝ} (ht : 0<t) :
    μ {ω | t ≤ dist (Q ω) (Q' ω)} ≤
      μ {ω | M < (B₂ ω (root ω)).card} +
        (M:ℝ≥0∞)*((∫⁻ ω,err ω (root ω) ∂μ)/ENNReal.ofReal t) :=
  visible_kernel_mtp_bound μ Q Q' B B₂ root endpoint err h.symm h.via h.inside h.cs h.diag h.incident
    t ht M h.measurableErr (h.measurableWindow t M) (h.massTransport t M)

theorem choose_visible_removal {μ : Measure Ω}
    (Q : ℕ→Ω→I→I→ℝ) (Q₀ : Ω→I→I→ℝ)
    (Q' : ℕ→ℕ→Ω→I→I→ℝ) (Q₀' : ℕ→Ω→I→I→ℝ)
    (B B₂ : ℕ→Ω→V→Finset V) (B₀ B₂₀ : Ω→V→Finset V)
    (root : ℕ→Ω→V) (root₀ : Ω→V) (ep : ℕ→Ω→I→V) (ep₀ : Ω→I→V)
    (err : ℕ→ℕ→Ω→V→ℝ≥0∞) (err₀ : ℕ→Ω→V→ℝ≥0∞)
    (hFin : ∀ m n, WindowVisibility μ (Q n) (Q' m n) (B n) (B₂ n) (root n) (ep n) (err m n))
    (hLim : ∀ m, WindowVisibility μ Q₀ (Q₀' m) B₀ B₂₀ root₀ ep₀ (err₀ m))
    (hSize : ∀ δ>(0:ℝ≥0∞), ∃ M : ℕ, μ {ω | M < (B₂₀ ω (root₀ ω)).card}≤δ ∧
      ∀ᶠ n in atTop, μ {ω | M < (B₂ n ω (root n ω)).card}≤δ)
    (hMean : ∀ δ>(0:ℝ≥0∞), ∃ m,
      (∫⁻ ω,err₀ m ω (root₀ ω) ∂μ) ≤ δ ∧ ∀ᶠ n in atTop, (∫⁻ ω,err m n ω (root n ω) ∂μ) ≤ δ) :
    ∀ t>(0:ℝ), ∀ δ>(0:ℝ≥0∞), ∃ m,
      μ {ω | t≤dist (Q₀' m ω) (Q₀ ω)}≤δ ∧
      ∀ᶠ n in atTop, μ {ω | t≤dist (Q n ω) (Q' m n ω)}≤δ := by
  apply select_window_errors μ Q Q₀ Q' Q₀'
    (fun M n => μ {ω | M < (B₂ n ω (root n ω)).card})
    (fun M => μ {ω | M < (B₂₀ ω (root₀ ω)).card})
    (fun m n => ∫⁻ ω, err m n ω (root n ω) ∂μ)
    (fun m => ∫⁻ ω,err₀ m ω (root₀ ω) ∂μ)
    hSize hMean
  · intro m n M t ht
    exact (hFin m n).measure_bound M ht
  · intro m M t ht
    simpa only [dist_comm (Q₀' m _) (Q₀ _)] using (hLim m).measure_bound M ht
end MakWindow
