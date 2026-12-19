import WassersteinQuarticMarginals
import WassersteinGaussianMoment

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem quartic_norm_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) :
    eLpNorm f 4 μ ^ (4:ℕ) = ∫⁻ x, ENNReal.ofReal (f x ^ (4:ℕ)) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

theorem scalar_quantile_fourth_limit
    (hHigher : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) 5 (gaussianReal 0 1) ≤ M) :
    Tendsto (fun n => eLpNorm (quantileVelocity n) 4 (gaussianReal 0 1) ^ (4:ℕ))
      atTop (𝓝 (ENNReal.ofReal (hermiteA^4 * 60))) := by
  let μ := gaussianReal 0 1
  let H := eLpNorm hermiteDisplacement 4 μ
  have hm := (memLp_hermite 4 (by norm_num) (by simp)).aestronglyMeasurable
  have htH : H ≠ ⊤ := (memLp_hermite 4 (by norm_num) (by simp)).eLpNorm_ne_top
  let d := fun n => eLpNorm (quantileVelocity n-hermiteDisplacement) 4 μ
  have hd : Tendsto d atTop (𝓝 0) := actual_quantile_Lp (by norm_num) (by norm_num) (by simp) hHigher
  have up (n : ℕ) : eLpNorm (quantileVelocity n) 4 μ ≤ d n + H := by
    convert eLpNorm_add_le ((velocity_meas n).aestronglyMeasurable.sub hm) hm (by norm_num : (1:ℝ≥0∞)≤4) using 2
    abel
  have down (n : ℕ) : H ≤ d n + eLpNorm (quantileVelocity n) 4 μ := by
    have he : hermiteDisplacement - quantileVelocity n = -(quantileVelocity n-hermiteDisplacement) := by abel
    have hu : H ≤ eLpNorm (hermiteDisplacement - quantileVelocity n) 4 μ +
        eLpNorm (quantileVelocity n) 4 μ := by
      convert eLpNorm_add_le (hm.sub (velocity_meas n).aestronglyMeasurable)
        (velocity_meas n).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞)≤4) using 2
      abel
    rw [he, eLpNorm_neg] at hu
    exact hu
  have hT : Tendsto (fun n => eLpNorm (quantileVelocity n) 4 μ) atTop (𝓝 H) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hda : Tendsto (fun n => d n + a) atTop (𝓝 a) := by simpa using hd.add tendsto_const_nhds
      filter_upwards [hda.eventually (Iio_mem_nhds ha)] with n hn
      exact lt_of_not_ge fun hn' => (not_lt_of_ge ((down n).trans (add_le_add_left hn' _))) hn
    · intro b hb
      have hdb : Tendsto (fun n => d n + H) atTop (𝓝 H) := by simpa using hd.add tendsto_const_nhds
      filter_upwards [hdb.eventually (Iio_mem_nhds hb)] with n hn
      exact (up n).trans_lt hn
  have hVal : H^ (4:ℕ) = ENNReal.ofReal (hermiteA ^ 4 * 60) := by
    dsimp [H]
    have hh : Integrable (fun x => ‖hermiteDisplacement x‖ ^ (4:ℕ)) μ := by
      simpa [show (4:ℝ≥0∞).toReal = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] using
        (memLp_hermite 4 (by norm_num) (by simp)).integrable_norm_rpow (by norm_num) (by simp)
    have hE (x : ℝ) : ‖hermiteDisplacement x‖ ^ (4:ℕ) = hermiteDisplacement x ^ 4 := by
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
    simp_rw [hE] at hh
    rw [quartic_norm_lintegral, ← ofReal_integral_eq_lintegral_ofReal hh
      (.of_forall fun _ => by positivity)]
    congr 1
    calc
      _ = ∫ x, hermiteA^4 * hermiteScalar x^4 ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun x => by simp [hermiteDisplacement, hermiteScalar, mul_pow]
      _ = _ := by rw [integral_const_mul, actual_hermite_fourth_scalar]
  simpa only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast, hVal] using hT.ennrpow_const 4

end HermiteGap
