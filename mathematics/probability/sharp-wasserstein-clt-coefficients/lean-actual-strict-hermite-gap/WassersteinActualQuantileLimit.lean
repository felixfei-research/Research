import WassersteinCDFExpansion
import WassersteinQuantile

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1600000

theorem inversion_error_linear (n : ℕ) (hn : 0<n) (x : ℝ) :
    invIntegral (cdfPrimitive n) x =
    (scale n : ℂ)*invIntegral (cdfFourierErr n) x -
       (scale n*hermiteA:ℝ) * ((2*Real.pi*((x^2-1)*gaussianPDFReal 0 1 x):ℝ):ℂ) := by
  have H (f : ℝ → ℂ) (hf : Integrable f volume) :
      Integrable (fun u => inverseSite x u * f u) volume :=
    hf.norm.mono' ((by unfold inverseSite; fun_prop : Continuous (inverseSite x)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (Filter.Eventually.of_forall fun u => by rw [norm_mul,norm_inverseSite,one_mul])
  have e (u : ℝ) : inverseSite x u * cdfPrimitive n u =
      (scale n:ℂ) * (inverseSite x u * cdfFourierErr n u) -
      (scale n*hermiteA:ℝ) * (inverseSite x u * (iFreq u^2*gaussChar u)) := by
    unfold cdfPrimitive
    ring
  unfold invIntegral
  simp_rw [e]
  rw [integral_sub ((H _ (cdfFourierErr_integrable n hn)).const_mul _)
    ((H _ (frequency_gauss_integrable 2)).const_mul _),
      integral_const_mul,integral_const_mul]
  rw [show (∫ u : ℝ, inverseSite x u * (iFreq u^2*gaussChar u)) =
    ((2*Real.pi*((x^2-1)*gaussianPDFReal 0 1 x):ℝ):ℂ) from inverse_gauss_second x]

theorem uniform_normalized_CDF_error (n : ℕ) (hn : 0<n) (x : ℝ) :
    |(lawCDF n x-gaussianCDF x)/scale n + hermiteA*(x^2-1)*gaussianPDFReal 0 1 x| ≤
    (∫ u, ‖cdfFourierErr n u‖)/(2*Real.pi) := by
  have hπ : 0<2*Real.pi := by positivity
  have ht := scale_pos n hn
  have h := actual_cdf_difference_inversion n hn x
  rw [inversion_error_linear n hn x] at h
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have E :
      (lawCDF n x-gaussianCDF x)/scale n + hermiteA*(x^2-1)*gaussianPDFReal 0 1 x =
      (invIntegral (cdfFourierErr n) x).re/(2*Real.pi) := by
    field_simp
    linear_combination -h
  rw [E,abs_div,abs_of_pos hπ,div_le_div_iff_of_pos_right hπ]
  apply (Complex.abs_re_le_norm _).trans
  unfold invIntegral
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul,norm_inverseSite,one_mul])

def normalizedQuantile (n : ℕ) (x : ℝ) : ℝ := lowerQuantile (lawCDF n) (gaussianCDF x)
def hermiteDisplacement (x : ℝ) := hermiteA*(x^2-1)

theorem actual_quantile_pointwise (x : ℝ) :
    Tendsto (fun n => (normalizedQuantile n x - x)/scale n) atTop (𝓝 (hermiteDisplacement x)) := by
  unfold normalizedQuantile
  have hpdf := gaussianPDFReal_pos 0 1 x (by norm_num)
  apply centered_quantile_from_local_expansion (d:=gaussianPDFReal 0 1 x) _ _ _ _
  · exact hpdf
  · intro n
    rw [show lawCDF n = cdf (normalizedSumLaw n) from funext (fun y => (cdf_eq_real _ y).symm)]
    exact monotone_cdf _
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact scale_pos n hn
  · intro v
    let y (n : ℕ) := x+scale n*v
    have hy : Tendsto y atTop (𝓝 x) := by simpa [y] using tendsto_const_nhds.add (scale_tendsto_zero.mul_const v)
    let R (n : ℕ) := (lawCDF n (y n)-gaussianCDF (y n))/scale n +
      hermiteA*(y n^2-1)*gaussianPDFReal 0 1 (y n)
    have hR : Tendsto R atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
        ?_ (by simpa using cdfFourierErr_normIntegral_tends_zero.div_const (2*Real.pi))
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simpa [R,Real.norm_eq_abs] using uniform_normalized_CDF_error n hn (y n)
    have hH : Tendsto (fun n => hermiteA*(y n^2-1)*gaussianPDFReal 0 1 (y n))
        atTop (𝓝 (hermiteDisplacement x*gaussianPDFReal 0 1 x)) := by
      have hC : Continuous (fun u => hermiteA*(u^2-1)*gaussianPDFReal 0 1 u) := by
        exact (continuous_const.mul ((continuous_id.pow 2).sub continuous_const)).mul (gauss_pdf_cont 1)
      exact (hC.continuousAt.tendsto.comp hy)
    have hD : Tendsto (fun n => (lawCDF n (y n)-gaussianCDF (y n))/scale n)
        atTop (𝓝 (-(hermiteDisplacement x*gaussianPDFReal 0 1 x))) := by
      simpa [R] using hR.sub hH
    have hG : Tendsto (fun n => (gaussianCDF (y n)-gaussianCDF x)/scale n)
        atTop (𝓝 (gaussianPDFReal 0 1 x*v)) := by
      by_cases hv : v=0
      · subst v
        simp [y]
      · have ht : Tendsto (fun n => scale n*v) atTop (𝓝[≠] (0:ℝ)) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨by simpa using scale_tendsto_zero.mul_const v,?_⟩
          filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
          exact mul_ne_zero (scale_pos n hn).ne' hv
        have hd := hasDerivAt_iff_tendsto_slope_zero.mp (gauss_cdf_deriv 1 (by norm_num) x)
        have hd' := (hd.comp ht).mul_const v
        apply hd'.congr'
        filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        simp only [Function.comp_apply,slope_def_module,smul_eq_mul,y]
        unfold gaussRealCDF gaussianCDF
        field_simp [(scale_pos n hn).ne',hv]
    have H := hD.add hG
    convert H using 1
    · funext n
      dsimp [y]
      ring
    · ring

end HermiteGap
