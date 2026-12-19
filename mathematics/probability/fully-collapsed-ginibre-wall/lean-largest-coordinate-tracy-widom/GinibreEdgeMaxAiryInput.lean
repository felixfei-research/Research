import GinibreEdgeMaxTracyWidom

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

/-- Standard unmarked Airy counting law, using the scaled coordinate v=x/√2.
The PGF is stated only on bounded intervals, and the independently named GUE Tracy–Widom
CDF is the unmarked no-point probability above the indicated threshold. -/
structure ClassicalUnmarkedAiryCountingLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Ai F₂ : ℝ → ℝ) where
  boxCount : ℝ → ℕ → Ω → ℕ
  tailCount : ℝ → Ω → ℕ
  boxMeasurable : ∀ s m, Measurable (boxCount s m)
  tailMeasurable : ∀ s, Measurable (tailCount s)
  boxEventuallyExact : ∀ s, ∀ᵐ ω ∂μ, ∀ᶠ m in (atTop : Filter ℕ), boxCount s m ω = tailCount s ω
  boundedPGF : ∀ (s : ℝ) (m : ℕ) (r : ℝ), 0 ≤ r → r ≤ 1 →
    edgeUnmarkedVoidSeries (volume.restrict (Ioc s (s+m))) (r:ℂ) (edgeAiryReference Ai) =
      ∫ ω, (((1-r)^boxCount s m ω : ℝ):ℂ) ∂μ
  classicalMaximumCDF : ∀ s, F₂ (Real.sqrt 2*s) = μ.real {ω | tailCount s ω = 0}

/-- Scalar thinning and the growing-window limit follow by actual bounded convergence
from the unmarked Airy data, without any marked/wall limit as a hypothesis. -/
theorem classicalUnmarkedAiryFredholmCDF_of_countingLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Ai F₂ : ℝ → ℝ)
    (H : ClassicalUnmarkedAiryCountingLaw μ Ai F₂) :
    ClassicalUnmarkedAiryFredholmCDF Ai F₂ := by
  intro s r hr hR
  simp_rw [fun m : ℕ => H.boundedPGF s m (r m) (hr m).1 (hr m).2]
  let g (ω : Ω) : ℂ := ((0:ℝ) ^ H.tailCount s ω : ℝ)
  have ht : Tendsto (fun m : ℕ => ∫ ω, (((1-r m)^H.boxCount s m ω:ℝ):ℂ) ∂μ)
    atTop (𝓝 (∫ ω, g ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro m
      exact (Complex.continuous_ofReal.measurable.comp
        ((measurable_const (a := (1-r m:ℝ))).pow (H.boxMeasurable s m))).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      filter_upwards [] with ω
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hr m).2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr (hr m).2) (sub_le_self _ (hr m).1)
    · filter_upwards [H.boxEventuallyExact s] with ω hω
      have hh : Tendsto (fun m => (((1-r m)^H.tailCount s ω:ℝ):ℂ)) atTop (𝓝 (g ω)) := by
        have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hR).pow (H.tailCount s ω)
        simpa only [g,Function.comp_def,sub_self] using (Complex.continuous_ofReal.tendsto _).comp h
      apply hh.congr'
      filter_upwards [hω] with m hm
      rw [hm]
  have hG : (∫ ω, g ω ∂μ) = (F₂ (Real.sqrt 2*s):ℂ) := by
    let S := {ω : Ω | H.tailCount s ω = 0}
    have hS : MeasurableSet S := (H.tailMeasurable s) (measurableSet_singleton (0:ℕ))
    have he : g = S.indicator (fun _ => (1:ℂ)) := by
      ext ω
      by_cases h : H.tailCount s ω = 0
      · simp [g,S,h]
      · simp [g,S,h,zero_pow]
    rw [he,integral_indicator hS,integral_const,Measure.real,Measure.restrict_apply_univ]
    change (μ.real S : ℝ) • (1:ℂ) = _
    rw [Complex.real_smul,mul_one,H.classicalMaximumCDF]
  exact hG ▸ ht

theorem edgeActual_ginibre_max_tracy_widom_from_unmarked_counts {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hcut : EdgeCriticalDenseness P)
    (hAiry : ClassicalUnmarkedAiryCountingLaw μ Ai F₂) (a t : ℝ) (ha : Real.sqrt 2 ≤ a)
    (HT : ∀ s, EdgeHermiteStripInput s) :
    Tendsto (fun n => edgeActualMaxCDF n a t) atTop (𝓝 (F₂ t:ℂ)) :=
  edgeActual_ginibre_max_tracy_widom_all P Ai F₂ H hcut
    (classicalUnmarkedAiryFredholmCDF_of_countingLaw μ Ai F₂ hAiry) a t ha HT

theorem edgeActual_ginibre_max_cdf_tracy_widom {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hcut : EdgeCriticalDenseness P)
    (hAiry : ClassicalUnmarkedAiryCountingLaw μ Ai F₂) (a t : ℝ) (ha : Real.sqrt 2 ≤ a)
    (HT : ∀ s, EdgeHermiteStripInput s) :
    Tendsto (fun n => (edgeActualMaxCDF n a t).re) atTop (𝓝 (F₂ t)) := by
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp
    (edgeActual_ginibre_max_tracy_widom_from_unmarked_counts μ P Ai F₂ H hcut hAiry a t ha HT)

#print axioms edgeActual_ginibre_max_cdf_tracy_widom
#print axioms edgeActual_ginibre_max_tracy_widom_from_unmarked_counts
end
end GinibreWall
