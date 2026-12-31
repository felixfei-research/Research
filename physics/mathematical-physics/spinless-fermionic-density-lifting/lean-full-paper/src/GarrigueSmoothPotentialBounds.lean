import GarrigueSobolevLine

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem square_integral_eq_norm (u : E→H) :
    (∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂μ) = (eLpNorm u 2 μ) ^ (2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
  norm_num

theorem potential_bound_critical (hd : 2 < Module.finrank ℝ E)
    (w : E→ℝ≥0∞) (hw : AEMeasurable w μ)
    (hm : (∫⁻ x, w x ^ ((Module.finrank ℝ E:ℝ)/2) ∂μ) ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u:E→H, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫⁻ x, w x*‖u x‖ₑ^(2:ℝ) ∂μ) ≤
      C*((∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ)+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ)) := by
  let d : ℝ := Module.finrank ℝ E
  have hdR : 2<d := by dsimp [d]; exact_mod_cast hd
  let p := d/2
  let q := d/(d-2)
  have hp : 1<p := by dsimp [p]; linarith
  have hq : 1<q := (lt_div_iff₀ (by linarith : 0<d-2)).mpr (by linarith)
  have hpq : p.HolderConjugate q := by
    refine ⟨?_,by linarith,by linarith⟩
    dsimp [p,q]; field_simp [show d≠0 by linarith, show d-2≠0 by linarith]; ring
  let M := (∫⁻ x, w x^p ∂μ) ^ (1/p)
  let A := (eLpNormLESNormFDerivOfEqInnerConst μ 2 : ℝ≥0∞)
  refine ⟨M*A^(2:ℝ),?_,?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
  intro u hu hc
  have hh := smooth_slice_lintegral_holder_square μ hpq hw hu.continuous.aestronglyMeasurable
  have hs := sobolev_critical_smooth_slice μ hd hu hc
  have heq : (∫⁻ x, ‖u x‖ₑ ^ (2*q) ∂μ) ^ (1/q) =
      (eLpNorm u (ENNReal.ofReal (2*q)) μ)^(2:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by finiteness), ENNReal.toReal_ofReal (by positivity), ← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hqEq : 2*q = 2*d/(d-2) := by dsimp [q]; ring
  rw [heq,hqEq] at hh
  refine hh.trans ?_
  change M * (eLpNorm u (ENNReal.ofReal (2*d/(d-2))) μ) ^ (2:ℝ) ≤ _
  calc
    _ ≤ M*(A*eLpNorm (fderiv ℝ u) 2 μ)^(2:ℝ) := mul_le_mul_left'
      (ENNReal.rpow_le_rpow hs (by norm_num)) _
    _ = M*A^(2:ℝ)*(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_assoc,
        show (∫⁻ x, ‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ)=(eLpNorm (fderiv ℝ u) 2 μ)^(2:ℝ) by
          rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp),ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]; norm_num]
    _ ≤ _ := mul_le_mul_left' le_add_self _

#print axioms square_integral_eq_norm
#print axioms potential_bound_critical
end GarrigueFull
