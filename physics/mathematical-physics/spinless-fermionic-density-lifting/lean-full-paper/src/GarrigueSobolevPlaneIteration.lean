import GarrigueSobolevPlanePower

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

def planePowerConstant (n : ℕ) : ℝ≥0 :=
  match n with
  | 0 => 1
  | n+1 => eLpNormLESNormFDerivOneConst μ 2 * (n+2:ℕ) * planePowerConstant n

theorem plane_power_integral_eq {u : E → H} (k : ℝ≥0) (hk : 0 < k) :
    (∫⁻ x, ‖u x‖ₑ ^ (2*(k:ℝ)) ∂μ) ^ ((2:ℝ)⁻¹) =
      (eLpNorm u (2*(k:ℝ≥0∞)) μ) ^ (k:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
  rw [← ENNReal.rpow_mul]
  congr 1
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem sobolev_plane_integer_powers (hd : Module.finrank ℝ E = 2)
    {u : E → H} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (n : ℕ) :
    (eLpNorm u (2*((n+1:ℕ):ℝ≥0∞)) μ) ^ ((n+1:ℕ):ℝ) ≤
      (planePowerConstant μ n : ℝ≥0∞) *
        (max (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)) ^ ((n+1:ℕ):ℝ) := by
  let R := max (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)
  have hD : eLpNorm (fderiv ℝ u) 2 μ ≤ R := le_max_right _ _
  induction n with
  | zero =>
      simpa [planePowerConstant,R] using le_max_left (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)
  | succ n ih =>
      have h := sobolev_plane_power_step μ hd hu hc ((n+2:ℕ):ℝ≥0) (by exact_mod_cast (show 1<n+2 by omega))
      have hdiff : (((n+2:ℕ):ℝ≥0):ℝ)-1 = (n+1:ℕ) := by push_cast; ring
      rw [hdiff] at h
      have he := plane_power_integral_eq μ (u:=u) ((n+1:ℕ):ℝ≥0) (by positivity)
      push_cast at he h
      rw [he] at h
      push_cast at h ⊢ ih
      rw [show ((n:ℝ≥0∞)+2)=↑n+1+1 by ring, show ((n:ℝ)+2)=↑n+1+1 by ring] at h
      simp only [add_assoc] at h ⊢
      rw [show ((n:ℝ≥0∞)+(1+1))=↑n+2 by ring, show ((n:ℝ)+(1+1))=↑n+2 by ring] at h ⊢
      apply h.trans
      calc
        _ ≤ (eLpNormLESNormFDerivOneConst μ 2 : ℝ≥0∞) * (↑n+2) *
          ((planePowerConstant μ n : ℝ≥0∞) * R ^ ((n:ℝ)+1)) * R := by
            exact mul_le_mul' (mul_le_mul_left' ih _) hD
        _ = _ := by
          rw [planePowerConstant]
          push_cast
          change _ = (eLpNormLESNormFDerivOneConst μ 2 : ℝ≥0∞) * (↑n+2) *
            (planePowerConstant μ n : ℝ≥0∞) * R ^ (↑n+2:ℝ)
          rw [show (↑n+2:ℝ)=(↑n+1)+1 by ring, ENNReal.rpow_add_of_nonneg (↑n+1) 1 (by positivity) (by norm_num), ENNReal.rpow_one]
          ring

#print axioms plane_power_integral_eq
#print axioms sobolev_plane_integer_powers
end GarrigueFull
