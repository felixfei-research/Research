import WassersteinQuarticLower

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def scalarQuantileCost (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((normalizedQuantile (n+1) x-x)^4) ∂gaussianReal 0 1

/-- One-dimensional monotone transport optimality, for the actual two given laws. -/
def ScalarMonotoneFourth : Prop :=
  ∀ n (κ : Measure (ℝ×ℝ)), κ.map Prod.fst = gaussianReal 0 1 →
    κ.map Prod.snd = normalizedSumLaw (n+1) → scalarQuantileCost n ≤ ∫⁻ q, scalarDrop q ∂κ

theorem true_scalar_fourth_le (hO : ScalarMonotoneFourth) (n : ℕ) :
    2 * scalarQuantileCost n ≤ (actualWasserstein 4 gaussian2 (jointSumLaw (n+1))) ^ (4:ℕ) := by
  have h (π : Coupling gaussian2 (jointSumLaw (n+1))) :
      2 * scalarQuantileCost n ≤ eLpNorm (fun z => physicalDistance z.1 z.2) 4 π.val ^ (4:ℕ) := by
    rw [quartic_norm_lintegral]
    exact four_cost_sum_marginals _ _ π _ (hO n)
  let c := 2 * scalarQuantileCost n
  have hroot : c ^ (1/4 : ℝ) ≤ actualWasserstein 4 gaussian2 (jointSumLaw (n+1)) := by
    apply le_iInf
    intro π
    have hπ := ENNReal.rpow_le_rpow (h π) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hπ
    norm_num at hπ
    exact hπ
  have hπ := pow_le_pow_left' hroot 4
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hπ
  norm_num at hπ
  exact hπ

theorem true_scaled_fourth_le (hO : ScalarMonotoneFourth) (n : ℕ) :
    2 * eLpNorm (quantileVelocity n) 4 (gaussianReal 0 1) ^ (4:ℕ) ≤ scaledActualWp 4 n ^ (4:ℕ) := by
  let a := 1/scale (n+1)
  have ha : 0 ≤ a := one_div_nonneg.mpr (scale_pos _ (by omega)).le
  have hscale :
      eLpNorm (quantileVelocity n) 4 (gaussianReal 0 1) ^ (4:ℕ) =
        ENNReal.ofReal a ^ (4:ℕ) * scalarQuantileCost n := by
    rw [quartic_norm_lintegral, scalarQuantileCost, ← lintegral_const_mul]
    · apply lintegral_congr
      intro x
      rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 1
      simp [quantileVelocity, a, div_eq_mul_inv, mul_comm]
    · exact (ENNReal.continuous_ofReal.measurable).comp
        (((quantile_meas _ (by omega)).sub measurable_id).pow_const 4)
  rw [hscale, scaledActualWp, mul_pow]
  calc
    _ = ENNReal.ofReal a ^ (4:ℕ) * (2 * scalarQuantileCost n) := by ac_rfl
    _ ≤ _ := mul_le_mul_left' (true_scalar_fourth_le hO n) _

theorem actual_quantitative_liminf (hO : ScalarMonotoneFourth)
    (hHigher : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) 5 (gaussianReal 0 1) ≤ M) :
    (120:ℝ≥0∞) ≤ Filter.liminf
      (fun n => (scaledActualWp 4 n / ENNReal.ofReal hermiteA) ^ (4:ℕ)) atTop := by
  let a := ENNReal.ofReal hermiteA
  have hapos : 0 < hermiteA := by unfold hermiteA; positivity
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hapos).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have E : ENNReal.ofReal (hermiteA ^ 4 * 60) = a^4 * 60 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hapos.le]
    norm_num [a]
  let b := 2*(a⁻¹)^4
  have hbt : b ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by norm_num)
    exact ENNReal.pow_ne_top (by simpa using ha0)
  have hB : b * ENNReal.ofReal (hermiteA^4 * 60) = 120 := by
    rw [E]
    dsimp [b]
    rw [show 2 * (a⁻¹)^4 * (a^4 * 60) = 2 * ((a⁻¹)^4 * a^4) * 60 by ac_rfl,
      ← mul_pow, ENNReal.inv_mul_cancel ha0 hat]
    norm_num
  have h := ENNReal.Tendsto.const_mul (scalar_quantile_fourth_limit hHigher) (Or.inr hbt)
  rw [hB] at h
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [h.eventually (Ioi_mem_nhds hc)] with n hn
  apply hn.le.trans
  rw [div_eq_mul_inv, mul_pow]
  calc
    b * eLpNorm (quantileVelocity n) 4 (gaussianReal 0 1) ^ (4:ℕ) =
      (2 * eLpNorm (quantileVelocity n) 4 (gaussianReal 0 1) ^ (4:ℕ)) * (a⁻¹)^4 := by
        dsimp [b]
        ac_rfl
    _ ≤ _ := mul_le_mul_right' (true_scaled_fourth_le hO n) _

#print axioms actual_quantitative_liminf
end HermiteGap
