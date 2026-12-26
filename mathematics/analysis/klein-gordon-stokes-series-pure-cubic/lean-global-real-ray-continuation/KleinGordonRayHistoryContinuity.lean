import KleinGordonKnownRayForcing

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem rayHistory_continuous_away_endpoints (f : ℝ→Wiener) (a : ℝ)
    (hfc : Causal f) (hcont : ContinuousOn f (Icc 0 a)) (x : ℝ) (hx0 : x≠0) (hxa : x≠a) :
    ContinuousAt (rayHistory f a) x := by
  have hconst : ContinuousAt (fun _ : ℝ => (0:Wiener)) x := continuousAt_const
  by_cases hneg : x<0
  · apply hconst.congr
    filter_upwards [isOpen_Iio.eventually_mem (show x∈Iio 0 from hneg)] with s hs
    have hf0 := hfc s hs
    by_cases h : s≤a
    · rw [rayHistory,indicator_of_mem (show s∈Iic a from h),hf0]
    · rw [rayHistory,indicator_of_notMem (show s∉Iic a from h)]
  · by_cases hpos : a<x
    · apply hconst.congr
      filter_upwards [isOpen_Ioi.eventually_mem (show x∈Ioi a from hpos)] with s hs
      rw [rayHistory,indicator_of_notMem (show s∉Iic a from not_le.mpr (show a<s from hs))]
    · have hx : x∈Ioo 0 a := ⟨by exact lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hx0),
        lt_of_le_of_ne (le_of_not_gt hpos) hxa⟩
      have hi : Icc 0 a∈nhds x := mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
      apply (hcont.continuousAt hi).congr
      filter_upwards [isOpen_Ioo.eventually_mem hx] with s hs
      rw [rayHistory,indicator_of_mem (show s∈Iic a from hs.2.le)]

/-- Actual convolution of a Bochner-integrable input with a bounded input
continuous away from two endpoints is continuous. The cutoff points have zero
Lebesgue measure; dominated convergence uses a single integrable majorant. -/
theorem rayConv_continuous_of_two_cutoffs (f g : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g)
    (a : ℝ) (hgc : ∀ x, x≠0→x≠a→ContinuousAt g x) : Continuous (rayConv f g) := by
  obtain ⟨hgi,B,hB,hgB⟩ := hg
  apply continuous_iff_continuousAt.2
  intro x
  change Tendsto (fun z => ∫ s,wienerConvolution (f s) (g (z-s))) (nhds x)
    (nhds (∫ s,wienerConvolution (f s) (g (x-s))))
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (α:=ℝ) (G:=Wiener) (ι:=ℝ)
      (fun s=>‖f s‖*B)
  · apply Eventually.of_forall
    intro z
    exact hf.1.aestronglyMeasurable.convolution_integrand_snd wienerConvolutionCLM hgi.aestronglyMeasurable z
  · apply Eventually.of_forall
    intro z
    apply Eventually.of_forall
    intro s
    exact (wienerConvolution_norm_le _ _).trans (mul_le_mul_of_nonneg_left (hgB _) (norm_nonneg _))
  · exact hf.1.norm.mul_const B
  · have ha0 : ∀ᵐ s : ℝ ∂volume, s≠x :=
      (measure_eq_zero_iff_ae_notMem (s:={x}) (μ:=volume)).1 (measure_singleton x)
    have haa : ∀ᵐ s : ℝ ∂volume, s≠x-a :=
      (measure_eq_zero_iff_ae_notMem (s:={x-a}) (μ:=volume)).1 (measure_singleton (x-a))
    filter_upwards [ha0,haa] with s hs0 hsa
    have h0 : x-s≠0 := by intro h;apply hs0;linarith
    have ha' : x-s≠a := by intro h;apply hsa;linarith
    have hsub : ContinuousAt (fun z : ℝ => z-s) x := continuousAt_id.sub continuousAt_const
    have hcont : ContinuousAt (fun z : ℝ => g (z-s)) x := ContinuousAt.comp (f:=fun z : ℝ=>z-s) (x:=x) (hgc (x-s) h0 ha') hsub
    exact ((wienerConvolutionCLM (f s)).continuous.continuousAt.comp hcont).tendsto

/-- All folds of degree at least two are continuous even if the original
bounded causal history has jumps at zero and its endpoint. -/
theorem rayFold_continuous_of_two_cutoffs (g : ℝ→Wiener) (hg : BoundedIntegrable g)
    (a : ℝ) (hgc : ∀ x, x≠0→x≠a→ContinuousAt g x) (n : ℕ) : Continuous (rayFold g (n+2)) := by
  change Continuous (rayConv g (rayFold g (n+1)))
  rw [rayConv_comm]
  exact rayConv_continuous_of_two_cutoffs _ _ (rayFold_boundedIntegrable g hg _) hg a hgc

end KGActual

#print axioms KGActual.rayConv_continuous_of_two_cutoffs
#print axioms KGActual.rayFold_continuous_of_two_cutoffs
