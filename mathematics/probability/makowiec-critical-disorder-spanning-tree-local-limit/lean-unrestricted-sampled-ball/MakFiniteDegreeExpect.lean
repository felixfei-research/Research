import MakPWITSampledDegree
open MeasureTheory Finset Filter
open scoped ENNReal Topology
namespace MakWindow
variable {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def treeDegree (T : Ω→SimpleGraph V) (ω : Ω) (v : V) : ℕ := by
  classical
  exact (T ω).degree v

theorem finite_gibbs_root_mean_degree (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω→SimpleGraph V) (o : Ω→V) (hT : ∀ᵐ ω ∂μ,(T ω).IsTree)
    (hO : (∫⁻ ω,(treeDegree T ω (o ω):ℝ≥0∞) ∂μ) =
      ∫⁻ ω,uniformRootAverage (fun v => (treeDegree T ω v:ℝ≥0∞)) ∂μ) :
    (∫⁻ ω,(treeDegree T ω (o ω):ℝ≥0∞) ∂μ)≤2 := by
  classical
  rw [hO]
  calc
    _ ≤ ∫⁻ _ : Ω,(2:ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hT] with ω hω
      have hN := (T ω).sum_degrees_eq_twice_card_edges
      have hCard := hω.card_edgeFinset
      have hN' : ∑ v : V,treeDegree T ω v≤2*Fintype.card V := by
        change ∑ v : V,(T ω).degree v≤_
        omega
      have hb : (Fintype.card V : ℝ≥0∞)≠0 := by
        exact_mod_cast (show Fintype.card V≠0 from Fintype.card_ne_zero)
      have ht : (Fintype.card V : ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
      apply (ENNReal.div_le_iff hb ht).mpr
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le.mpr hN' : (↑(∑ v : V,treeDegree T ω v):ℝ≥0∞)≤↑(2*Fintype.card V))
    _ = 2 := by simp

/-- The actual capped window counts can pass through the marked law without
any uniform integrability assumption: the cap is kept through the limit. -/
theorem transfer_clipped_root_degree (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ→Ω→ℕ) (d : Ω→ℕ) (M : ℕ)
    (hM : ∀ n,Measurable (D n)) (hm : Measurable d)
    (hD : ∀ n,(∫⁻ ω,(D n ω:ℝ≥0∞) ∂μ)≤2)
    (hLim : Tendsto (fun n => ∫ ω,(min M (D n ω):ℝ) ∂μ) atTop
      (𝓝 (∫ ω,(min M (d ω):ℝ) ∂μ))) :
    (∫⁻ ω,min (M:ℝ≥0∞) (d ω:ℝ≥0∞) ∂μ)≤2 := by
  have hOne (D : Ω→ℕ) (hD : Measurable D) :
      ENNReal.ofReal (∫ ω,(min M (D ω):ℝ) ∂μ) =
        ∫⁻ ω,min (M:ℝ≥0∞) (D ω:ℝ≥0∞) ∂μ := by
    have hg : Measurable (fun ω => (min M (D ω):ℝ)) :=
      (measurable_of_countable (fun z : ℕ => (min M z:ℝ))).comp hD
    have hi := (integrable_const (μ := μ) (M:ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact_mod_cast min_le_left M (D ω))
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
    simp
  have hh := ENNReal.tendsto_ofReal hLim
  simp_rw [hOne _ (hM _)] at hh
  rw [hOne _ hm] at hh
  apply le_of_tendsto hh
  exact Eventually.of_forall fun n => (lintegral_mono fun ω => min_le_right (M:ℝ≥0∞) (D n ω:ℝ≥0∞)).trans (hD n)
end MakWindow
