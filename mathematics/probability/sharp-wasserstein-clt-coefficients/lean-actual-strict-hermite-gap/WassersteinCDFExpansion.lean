import WassersteinIntegratedError

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1800000

def cdfPrimitive (n : ℕ) (u : ℝ) : ℂ :=
  (scale n : ℂ)*cdfFourierErr n u - (scale n * hermiteA : ℝ) * (iFreq u^2 * gaussChar u)

theorem cdfPrimitive_integrable (n : ℕ) (hn : 0<n) : Integrable (cdfPrimitive n) volume :=
  ((cdfFourierErr_integrable n hn).const_mul _).sub ((frequency_gauss_integrable 2).const_mul _)

theorem gaussChar_integrable : Integrable gaussChar volume := by
  simpa using frequency_gauss_integrable 0

theorem normalizedChar_integrable (n : ℕ) (hn : 0<n) :
    Integrable (charFun (normalizedSumLaw n)) volume := by
  have H : Integrable (fun u : ℝ => Real.exp (-u^2/4)) volume := by
    simpa [neg_mul,div_eq_mul_inv,mul_comm] using gaussian_abs_nat_moment (1/4) (by norm_num) 0
  exact H.mono' measurable_charFun.aestronglyMeasurable
    (Filter.Eventually.of_forall (true_normalized_gaussian_envelope n hn))

theorem cdfPrimitive_derivative_ae (n : ℕ) (hn : 0<n) :
    freqDerivative (cdfPrimitive n) =ᵐ[volume]
      (fun u => charFun (normalizedSumLaw n) u - gaussChar u) := by
  have hn0 : (scale n : ℂ) ≠ 0 := by exact_mod_cast (scale_pos n hn).ne'
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with u hu
  have hi : iFreq u ≠ 0 := by unfold iFreq; simpa
  unfold freqDerivative cdfPrimitive cdfFourierErr iFreq at *
  unfold edgeDiff edgeLeading
  have huC : (u:ℂ) ≠ 0 := by exact_mod_cast hu
  field_simp [huC]
  <;> ring

theorem normalizedCDF_tendsto_atBot (n : ℕ) : Tendsto (lawCDF n) atBot (𝓝 0) := by
  have E : lawCDF n = cdf (normalizedSumLaw n) := funext fun x => (cdf_eq_real _ _).symm
  rw [E]
  exact tendsto_cdf_atBot _

theorem gaussCDF_tendsto_atBot : Tendsto gaussianCDF atBot (𝓝 0) := by
  have E : gaussianCDF = cdf (gaussianReal 0 1) := funext fun x => (cdf_eq_real _ _).symm
  rw [E]
  exact tendsto_cdf_atBot _

theorem actual_cdf_difference_inversion (n : ℕ) (hn : 0<n) (x : ℝ) :
    (invIntegral (cdfPrimitive n) x).re = 2*Real.pi*(lawCDF n x - gaussianCDF x) := by
  let F (x : ℝ) := (invIntegral (cdfPrimitive n) x).re - 2*Real.pi*(lawCDF n x-gaussianCDF x)
  have hI : Integrable (freqDerivative (cdfPrimitive n)) volume :=
    ((normalizedChar_integrable n hn).sub gaussChar_integrable).congr (cdfPrimitive_derivative_ae n hn).symm
  have invD (z : ℝ) : invIntegral (freqDerivative (cdfPrimitive n)) z =
      ((2*Real.pi*(trueDensity n z - gaussianPDFReal 0 1 z):ℝ):ℂ) := by
    unfold invIntegral
    have E := (cdfPrimitive_derivative_ae n hn).mono (fun u e => congrArg (inverseSite z u * ·) e)
    rw [integral_congr_ae E]
    simp_rw [mul_sub]
    have hm : AEStronglyMeasurable (inverseSite z) volume :=
      (show Continuous (inverseSite z) by unfold inverseSite; fun_prop).aestronglyMeasurable
    rw [integral_sub
      ((normalizedChar_integrable n hn).bdd_mul' hm
        (Filter.Eventually.of_forall fun u => (norm_inverseSite z u).le))
      (gaussChar_integrable.bdd_mul' hm
        (Filter.Eventually.of_forall fun u => (norm_inverseSite z u).le)),
      actual_density_fourier n hn z]
    change _ - invIntegral gaussChar z = _
    rw [standardGaussian_exact_inverse]
    push_cast
    ring
  have hd (z : ℝ) : HasDerivAt F 0 z := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      (invIntegral_deriv _ (cdfPrimitive_integrable n hn) hI z)
    rw [invD] at h1
    have h2 := ((actual_lawCDF_hasDerivAt n hn z).sub
      (gauss_cdf_deriv 1 (by norm_num) z)).const_mul (2*Real.pi)
    convert h1.sub h2 using 1
    simp [Complex.reCLM_apply]
  have hc : ∀ y z, F y=F z :=
    fun y z => is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
      (fun a => (hd a).deriv) y z
  have hl : Tendsto F atBot (𝓝 0) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp (invIntegral_tendsto_bot (cdfPrimitive n))
    have h2 := ((normalizedCDF_tendsto_atBot n).sub gaussCDF_tendsto_atBot).const_mul (2*Real.pi)
    simpa [F, Function.comp_def] using h1.sub h2
  have h0 : F x = 0 := by
    have e : F = fun _ => F x := funext fun y => hc y x
    rw [e] at hl
    exact tendsto_nhds_unique tendsto_const_nhds hl
  exact sub_eq_zero.mp h0

end HermiteGap
