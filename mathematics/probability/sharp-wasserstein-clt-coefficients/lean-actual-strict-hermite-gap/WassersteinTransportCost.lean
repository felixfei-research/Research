import WassersteinCouplingUpper
import WassersteinSineLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 2800000

theorem distance_nonneg (a b : Plane) : 0 ≤ physicalDistance a b :=
  Real.sqrt_nonneg _
theorem first_difference_le (a b : Plane) : |a.1-b.1| ≤ physicalDistance a b := by
  unfold physicalDistance
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a.2-b.2)])

def testFirst (z : Plane) : ℝ := Real.sin z.1

theorem sin_lipschitz : LipschitzWith 1 Real.sin := by
  have h : LipschitzOnWith 1 Real.sin univ := convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt) fun x _ =>
      NNReal.coe_le_coe.mp (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
  exact lipschitzOnWith_univ.mp h

theorem test_diff_bound (a b : Plane) : ‖testFirst a-testFirst b‖ ≤ physicalDistance a b :=
  (by simpa [Real.dist_eq,testFirst,Real.norm_eq_abs] using sin_lipschitz.dist_le_mul a.1 b.1 :
    ‖testFirst a-testFirst b‖ ≤ |a.1-b.1|).trans (first_difference_le _ _)

theorem coupling_prob (μ ν : Measure Plane) [IsProbabilityMeasure μ] (π : Coupling μ ν) :
    IsProbabilityMeasure π.val := by
  constructor
  calc
    π.val univ = (π.val.map Prod.fst) univ := by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
    _ = 1 := by rw [π.property.1,measure_univ]

theorem absolute_test_le_cost {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) (hp : 1≤p) (f g c : α→ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hc : AEStronglyMeasurable c μ)
    (hc0 : ∀ x, 0≤c x) (hw : ∀ x, ‖f x-g x‖≤c x) :
    ENNReal.ofReal |(∫ z,f z ∂μ) - ∫ z,g z ∂μ| ≤ eLpNorm c p μ := by
  rw [←integral_sub hf hg]
  have hi : Integrable (fun z => f z-g z) μ := hf.sub hg
  have hnorm : |∫ z, f z-g z ∂μ| ≤ ∫ z, ‖f z-g z‖ ∂μ :=
    by simpa only [← Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) (fun z => f z-g z))
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (.of_forall fun _ => norm_nonneg _)]
  refine (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hw z))).trans ?_
  have h := eLpNorm_le_eLpNorm_of_exponent_le hp hc
  rwa [eLpNorm_one_eq_lintegral_enorm,
    show (fun z => ‖c z‖ₑ) = (fun z => ENNReal.ofReal (c z)) from
      funext fun z => Real.enorm_eq_ofReal (hc0 z)] at h

theorem test_cost_lower (p : ℝ≥0∞) (hp : 1 ≤ p)
    (μ ν : Measure Plane) [IsProbabilityMeasure μ] (π : Coupling μ ν) :
    ENNReal.ofReal |(∫ z,testFirst z ∂μ) - ∫ z,testFirst z ∂ν| ≤
      eLpNorm (fun z => physicalDistance z.1 z.2) p π.val := by
  letI := coupling_prob μ ν π
  have hFm : Measurable testFirst := Real.continuous_sin.measurable.comp measurable_fst
  have hI (T : Plane × Plane → Plane) (ht : Measurable T) :
      Integrable (testFirst ∘ T) π.val :=
    (integrable_const (1:ℝ)).mono' (hFm.comp ht).aestronglyMeasurable
      (.of_forall fun z => by simpa [testFirst,Real.norm_eq_abs,Function.comp_apply] using Real.abs_sin_le_one (T z).1)
  have h₁ : (∫ z,testFirst z ∂μ) = ∫ z, (testFirst ∘ Prod.fst) z ∂π.val := by
    have H : (∫ z,testFirst z ∂π.val.map Prod.fst) = ∫ z,(testFirst ∘ Prod.fst) z ∂π.val :=
      integral_map measurable_fst.aemeasurable hFm.aestronglyMeasurable
    rwa [π.property.1] at H
  have h₂ : (∫ z,testFirst z ∂ν) = ∫ z, (testFirst ∘ Prod.snd) z ∂π.val := by
    have H : (∫ z,testFirst z ∂π.val.map Prod.snd) = ∫ z,(testFirst ∘ Prod.snd) z ∂π.val :=
      integral_map measurable_snd.aemeasurable hFm.aestronglyMeasurable
    rwa [π.property.2] at H
  have hC : Continuous (fun z : Plane×Plane => physicalDistance z.1 z.2) := by
    unfold physicalDistance
    fun_prop
  rw [h₁,h₂]
  exact absolute_test_le_cost π.val p hp _ _ _ (hI Prod.fst measurable_fst)
    (hI Prod.snd measurable_snd) hC.aestronglyMeasurable (fun z => distance_nonneg _ _)
    (fun z => test_diff_bound z.1 z.2)

theorem Wasserstein_test_lower (p : ℝ≥0∞) (hp : 1≤p) (μ ν : Measure Plane) [IsProbabilityMeasure μ] :
    ENNReal.ofReal |(∫ z,testFirst z ∂μ) - ∫ z,testFirst z ∂ν| ≤ actualWasserstein p μ ν :=
  le_iInf fun π => test_cost_lower p hp μ ν π

end HermiteGap

namespace HermiteGap
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem product_sin_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ z,testFirst z ∂μ.prod μ) = ∫ x, Real.sin x ∂μ := by
  have hp : (μ.prod μ).map Prod.fst = μ := by simp
  calc
    _ = ∫ x, Real.sin x ∂(μ.prod μ).map Prod.fst := by
      symm
      exact integral_map measurable_fst.aemeasurable Real.continuous_sin.aestronglyMeasurable
    _ = _ := by rw [hp]

theorem gaussian_sin_zero : (∫ x, Real.sin x ∂gaussianReal 0 1) = 0 := by
  rw [sine_char_im, charFun_gaussianReal]
  simp [Complex.exp_im]

theorem Wasserstein_positive_order (p : ℝ≥0∞) (hp : 1≤p) :
    ∃ c>0, ∀ᶠ n in atTop,
      ENNReal.ofReal c ≤ ENNReal.ofReal (1/scale (n+1)) * actualWasserstein p gaussian2 (jointSumLaw (n+1)) := by
  let C := hermiteA * Real.exp (-(1:ℝ)/2)
  have hC : 0<C := mul_pos (by unfold hermiteA; positivity) (Real.exp_pos _)
  refine ⟨C/2,by positivity,?_⟩
  have E := scaled_sine_expectation.abs
  change Tendsto (fun n => |(∫ x, Real.sin x ∂normalizedSumLaw (n+1))/scale (n+1)|) atTop (𝓝 |(-C)|) at E
  rw [abs_neg, abs_of_pos hC] at E
  have E' : ∀ᶠ n in atTop, C/2 < |(∫ x, Real.sin x ∂normalizedSumLaw (n+1))/scale (n+1)| :=
    E.eventually (Ioi_mem_nhds (by linarith [hC] : C/2<C))
  filter_upwards [E'] with n hn
  have H := Wasserstein_test_lower p hp gaussian2 (jointSumLaw (n+1))
  have hs : 0<scale (n+1) := scale_pos _ (by omega)
  rw [product_sin_integral,product_sin_integral,gaussian_sin_zero,zero_sub,abs_neg] at H
  have H' := mul_le_mul_left' H (ENNReal.ofReal (1/scale (n+1)))
  rw [← ENNReal.ofReal_mul (by positivity : 0≤1/scale (n+1))] at H'
  refine (ENNReal.ofReal_le_ofReal hn.le).trans ?_
  rw [abs_div,abs_of_pos hs,div_eq_mul_inv]
  simpa only [one_div,mul_comm] using H'

end HermiteGap
