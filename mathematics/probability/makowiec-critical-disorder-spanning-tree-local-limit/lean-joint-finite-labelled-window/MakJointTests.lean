import MakMarkedLaw
open Filter MeasureTheory Finset
open scoped Topology
namespace MakWindow
variable {Ω E : Type*} [DecidableEq E] [Fintype E] [m : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem tendsto_of_every_strict_subsub {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ s : ℕ → ℕ, StrictMono s → ∃ s' : ℕ → ℕ, StrictMono s' ∧
      Tendsto (fun n => f (s (s' n))) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hn
  obtain ⟨U,hU,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨s, hs, hsU⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨s', _, ht⟩ := h s hs
  exact (ht.eventually hU).exists.elim (fun n hmem => hsU (s' n) hmem)

/-- Fixed-size joint test, once the observed true-kernel entries converge
in measure on an unmarked-environment coupling. No convergence of mark
samples on that coupling is assumed or needed. -/
theorem joint_pattern_moment_limit
    (K : ℕ → Ω → E → E → ℝ) (KL : Ω → E → E → ℝ)
    (hK : ∀ n, AEStronglyMeasurable (K n) μ)
    (hconv : TendstoInMeasure μ K atTop KL)
    (f : ℕ → Ω → ℝ) (fL : Ω → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (f n) μ)
    (hFconv : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (fL ω)))
    (A B : Finset E) (C D : ℝ) (hC : 0 ≤ C)
    (hFb : ∀ n, ∀ᵐ ω ∂μ, |f n ω| ≤ C)
    (hPb : ∀ n, ∀ᵐ ω ∂μ, |patternWeight A B (K n ω)| ≤ D) :
    Tendsto (fun n => ∫ ω, f n ω * patternWeight A B (K n ω) ∂μ) atTop
      (𝓝 (∫ ω, fL ω * patternWeight A B (KL ω) ∂μ)) := by
  apply tendsto_of_every_strict_subsub
  intro s hs
  obtain ⟨s', hs', hconv'⟩ := (hconv.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s',hs',?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => C*D)
  · intro n
    exact (hF _).mul ((patternWeight_continuous A B).comp_aestronglyMeasurable (hK _))
  · exact integrable_const _
  · intro n
    filter_upwards [hFb (s (s' n)), hPb (s (s' n))] with ω h1 h2
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h2 hC)
  · filter_upwards [hconv',hFconv] with ω h1 h2
    exact (h2.comp (hs.tendsto_atTop.comp hs'.tendsto_atTop)).mul
      ((patternWeight_continuous A B).continuousAt.tendsto.comp h1)

end MakWindow
