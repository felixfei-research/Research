import MakPhysicalEnvs
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer

/-- Equation (3) at the physical finite/PWIT graph laws, assuming only
the unmarked chart coupling, their rooted star moment bounds and mass
transport for the explicitly named transports. -/
theorem actual_eq3_rooted
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ∀ n, Ω→Sym2 (vertexAt n)→ℝ) (root : ∀ n, Ω→vertexAt n)
    (gaps : Ω→PWVertex→ℕ→ℝ) (b : ℕ→ℝ) (b₀ : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (gaps ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b₀*pwCost (gaps ω) (v,k))))
    (hb : Tendsto b atTop (𝓝 b₀))
    (hB : ∀ n,0≤b n) (hX : ∀ n ω f,0≤c n ω f)
    (hB₀ : 0≤b₀) (hX₀ : ∀ ω f,0≤pwCost (gaps ω) f)
    (hc : ∀ n f,Measurable (fun ω => c n ω f))
    (ho : ∀ n i,MeasurableSet {ω | root n ω=i})
    (hg : ∀ v k,Measurable (fun ω => gaps ω v k))
    (S : ℕ→ℝ) (r : ℕ→ℕ)
    (hSchedule : ∀ s : ℝ,∀ d : ℕ,∃ k,s≤S k ∧ d≤r k)
    (hFresh : ∀ R : ℕ,∀ᵐ ω ∂μ,∀ f,pwCost (gaps ω) f ≠ R)
    (hPrior : ∀ m, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∃ p : finiteRelabel n, originalUnmarkedPatch c root gaps arr S r n ω m p)
    {ε : ℝ} (hε : 0<ε)
    (L A : ℕ→ℝ) (hL : ∀ R,0≤L R) (hA : ∀ R,0≤A R) (hL0 : Tendsto L atTop (𝓝 0)) :
    let F n := finiteEnv n (c n) (root n) (b n) (hB n) (hX n) (hc n) (ho n)
    let G := pwitEnv gaps b₀ arr hs hB₀ hX₀ hg
    (∀ R,∀ᶠ n in atTop,
      (∫⁻ ω,(F n).longCost R ω ∂μ) ≤ ENNReal.ofReal (L R) ∧
      Integrable (fun ω => ((F n).degree R ω:ℝ)^2) μ ∧
      (∫ ω,((F n).degree R ω:ℝ)^2 ∂μ) ≤ A R) →
    (∀ R,
      (∫⁻ ω,G.longCost R ω ∂μ) ≤ ENNReal.ofReal (L R) ∧
      Integrable (fun ω => (G.degree R ω:ℝ)^2) μ ∧
      (∫ ω,(G.degree R ω:ℝ)^2 ∂μ) ≤ A R) →
    (∀ R D n,(∫⁻ ω,∑' j,(F n).degreeMass R D ω (root n ω) j ∂μ) =
      ∫⁻ ω,∑' i,(F n).degreeMass R D ω i (root n ω) ∂μ) →
    (∀ R D,(∫⁻ ω,∑' j,G.degreeMass R D ω [] j ∂μ) =
      ∫⁻ ω,∑' i,G.degreeMass R D ω i [] ∂μ) →
    (∀ R D n,(∫⁻ ω,∑' j,actualDeletedVertexMass (F n).N ((F n).keep R D) ε ω (root n ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass (F n).N ((F n).keep R D) ε ω i (root n ω) ∂μ) →
    (∀ R D,(∫⁻ ω,∑' j,actualDeletedVertexMass G.N (G.keep R D) ε ω [] j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass G.N (G.keep R D) ε ω i [] ∂μ) →
    Tendsto (fun n => ∫ ω,ε*rootDiagonal (completeConductanceNetwork (c n ω) (b n)) ε (root n ω) ∂μ)
      atTop (𝓝 (∫ ω,ε*rootDiagonal (pwNetwork (gaps ω) b₀ (hs ω)) ε [] ∂μ)) := by
  dsimp only
  intro hMom hMom₀ hMTD hMTD₀ hMTV hMTV₀
  let F n := finiteEnv n (c n) (root n) (b n) (hB n) (hX n) (hc n) (ho n)
  let G := pwitEnv gaps b₀ arr hs hB₀ hX₀ hg
  obtain ⟨e,_,hCharts⟩ := actual_unmarked_relabel μ c root gaps arr S r hc ho hg hPrior
  simp only [integral_const_mul]
  apply tendsto_const_nhds.mul
  refine annealed_uncut_root_resolvent μ (fun n => (F n).N) G.N root (fun _ => [])
    (fun R D n => (F n).keep R D) G.keep hε
    (fun n => (F n).measurable_uncut_root hε |>.aestronglyMeasurable)
    (G.measurable_uncut_root hε |>.aestronglyMeasurable)
    (fun R D n => (F n).measurable_cut_root R D hε |>.aestronglyMeasurable)
    (fun R D => G.measurable_cut_root R D hε |>.aestronglyMeasurable)
    ?_ hMTV hMTV₀ L A hL hA hL0 ?_ ?_
  · intro R D
    filter_upwards [hCharts,hFresh R] with ω hch hf
    exact canonical_cutoff_root_limit c root gaps arr S r ω (fun n => e n ω) hch hSchedule R hf D b b₀ hb
      (hs ω) hB (fun n => hX n ω) hB₀ (hX₀ ω) hε
  · intro R D hD
    filter_upwards [hMom R] with n ⟨hl,hi,hd⟩
    exact (F n).physical_budget μ R D hD (2/ε^2) (by positivity)
      (L R) (A R) (hL R) (hA R) hl hi hd (hMTD R D n)
  · intro R D hD
    obtain ⟨hl,hi,hd⟩ := hMom₀ R
    exact G.physical_budget μ R D hD (2/ε^2) (by positivity)
      (L R) (A R) (hL R) (hA R) hl hi hd (hMTD₀ R D)

end MakWindow
