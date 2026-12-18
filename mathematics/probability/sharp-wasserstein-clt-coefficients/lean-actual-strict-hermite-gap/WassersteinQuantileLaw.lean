import WassersteinActualQuantileLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1250000

theorem trueDensity_positive (n : ℕ) (x : ℝ) : 0 < trueDensity n x := by
  unfold trueDensity
  let f (y : ℝ) := gaussianPDFReal 0 (1/2) (x-y)
  have fp (y : ℝ) : 0 < f y := gaussianPDFReal_pos _ _ _ (by norm_num)
  have fI : Integrable f (residualLaw n) :=
    (integrable_const ((Real.sqrt Real.pi)⁻¹)).mono'
      (((gauss_pdf_cont _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => halfGaussianBound (x-y))
  rw [integral_pos_iff_support_of_nonneg (fun y => (fp y).le) fI]
  have h : Function.support f = univ := by
    ext y
    simp [Function.mem_support, (fp y).ne']
  simp [h]

theorem lawCDF_strictMono (n : ℕ) (hn : 0<n) : StrictMono (lawCDF n) :=
  strictMono_of_hasDerivAt_pos (actual_lawCDF_hasDerivAt n hn) (trueDensity_positive n)

theorem gaussianCDF_strictMono : StrictMono gaussianCDF :=
  strictMono_of_hasDerivAt_pos (gauss_cdf_deriv 1 (by norm_num))
    (fun x => gaussianPDFReal_pos _ _ _ (by norm_num))

theorem lawCDF_tendsto_atTop (n : ℕ) : Tendsto (lawCDF n) atTop (𝓝 1) := by
  rw [show lawCDF n = cdf (normalizedSumLaw n) from funext fun x => (cdf_eq_real _ _).symm]
  exact tendsto_cdf_atTop _

theorem gaussianCDF_tendsto_atTop : Tendsto gaussianCDF atTop (𝓝 1) := by
  rw [show gaussianCDF = cdf (gaussianReal 0 1) from funext fun x => (cdf_eq_real _ _).symm]
  exact tendsto_cdf_atTop _

theorem GaussianCDF_range : range gaussianCDF = Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,rfl⟩
    have e z : gaussianCDF z = cdf (gaussianReal 0 1) z := (cdf_eq_real _ _).symm
    have h₁ : 0 ≤ gaussianCDF (x-1) := by rw [e]; exact cdf_nonneg _ _
    have h₂ : gaussianCDF (x+1) ≤ 1 := by rw [e]; exact cdf_le_one _ _
    exact ⟨h₁.trans_lt (gaussianCDF_strictMono (by linarith : x-1<x)),
      (gaussianCDF_strictMono (by linarith : x<x+1)).trans_le h₂⟩
  · intro y hy
    have ha : ∀ᶠ x in atBot, gaussianCDF x < y :=
      gaussCDF_tendsto_atBot.eventually (Iio_mem_nhds hy.1)
    have hb : ∀ᶠ x in atTop, y < gaussianCDF x :=
      gaussianCDF_tendsto_atTop.eventually (Ioi_mem_nhds hy.2)
    obtain ⟨a,ha⟩ := ha.exists
    obtain ⟨b,hb⟩ := hb.exists
    have hab : a≤b := gaussianCDF_strictMono.le_iff_le.mp (ha.trans hb).le
    have hc : Continuous gaussianCDF := continuous_iff_continuousAt.mpr fun x =>
      (gauss_cdf_deriv 1 (by norm_num) x).continuousAt
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb.le⟩
    exact ⟨z,hz⟩

theorem lawCDF_hits (n : ℕ) (hn : 0<n) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ∃ z, lawCDF n z=y := by
  have ha : ∀ᶠ x in atBot, lawCDF n x < y := (normalizedCDF_tendsto_atBot n).eventually (Iio_mem_nhds hy.1)
  have hb : ∀ᶠ x in atTop, y < lawCDF n x := (lawCDF_tendsto_atTop n).eventually (Ioi_mem_nhds hy.2)
  obtain ⟨a,ha⟩ := ha.exists
  obtain ⟨b,hb⟩ := hb.exists
  have hab : a≤b := (lawCDF_strictMono n hn).le_iff_le.mp (ha.trans hb).le
  have hc : Continuous (lawCDF n) := continuous_iff_continuousAt.mpr fun x =>
    (actual_lawCDF_hasDerivAt n hn x).continuousAt
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨z,hz⟩

theorem lawCDF_quantile_inverse (n : ℕ) (hn : 0<n) (x : ℝ) :
    lawCDF n (normalizedQuantile n x) = gaussianCDF x := by
  have hx : gaussianCDF x ∈ Ioo 0 1 := by rw [←GaussianCDF_range]; exact ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := lawCDF_hits n hn hx
  have E : {t | gaussianCDF x ≤ lawCDF n t} = Ici z := by
    ext t
    rw [← hz]
    exact (lawCDF_strictMono n hn).le_iff_le
  rw [normalizedQuantile,lowerQuantile,E,csInf_Ici,hz]

theorem actual_quantile_pushforward (n : ℕ) (hn : 0<n) :
    (gaussianReal 0 1).map (normalizedQuantile n) = normalizedSumLaw n := by
  have hm : Monotone (normalizedQuantile n) := fun x y h =>
    (lawCDF_strictMono n hn).le_iff_le.mp (by
      rw [lawCDF_quantile_inverse n hn x,lawCDF_quantile_inverse n hn y]
      exact gaussianCDF_strictMono.monotone h)
  haveI : IsProbabilityMeasure ((gaussianReal 0 1).map (normalizedQuantile n)) :=
    Measure.isProbabilityMeasure_map hm.measurable.aemeasurable
  apply Measure.ext_of_Iic
  intro y
  have hy : lawCDF n y ∈ Ioo 0 1 := by
    have e z : lawCDF n z = cdf (normalizedSumLaw n) z := (cdf_eq_real _ _).symm
    have h₁ : 0 ≤ lawCDF n (y-1) := by rw [e]; exact cdf_nonneg _ _
    have h₂ : lawCDF n (y+1) ≤ 1 := by rw [e]; exact cdf_le_one _ _
    exact ⟨h₁.trans_lt (lawCDF_strictMono n hn (by linarith : y-1<y)),
      (lawCDF_strictMono n hn (by linarith : y<y+1)).trans_le h₂⟩
  rw [← GaussianCDF_range] at hy
  obtain ⟨z,hz⟩ := hy
  have E : normalizedQuantile n ⁻¹' Iic y = Iic z := by
    ext x
    change normalizedQuantile n x ≤ y ↔ x≤z
    rw [← (lawCDF_strictMono n hn).le_iff_le,lawCDF_quantile_inverse n hn x,← hz]
    exact gaussianCDF_strictMono.le_iff_le
  rw [Measure.map_apply hm.measurable measurableSet_Iic,E]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hz

end HermiteGap
