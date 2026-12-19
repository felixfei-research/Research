import HardyGaussianTail
open Set MeasureTheory
namespace HardyShortTime

/-- Density/volume proof of the uniform shifted inverse-square expectation.
The polar input is the ordinary Lebesgue integral of ‖z+w‖⁻² on a radius
√t ball. The probability normalization of the heat density is also named. -/
theorem translated_inverse_square_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (z : E)
    (ρ : E → ℝ) {t : ℝ} (ht : 0 < t)
    {D V N : ℝ} (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hρ : ∀ w, 0 ≤ ρ w) (hρmax : ∀ w, ρ w ≤ D / t^N)
    (hρint : Integrable ρ ν) (hρmass : (∫ w, ρ w ∂ν) = 1)
    (hprod : Integrable (fun w => ρ w / ‖z+w‖^2) ν)
    (hlocal : IntegrableOn (fun w => 1/‖z+w‖^2) {w : E | ‖z+w‖ ≤ Real.sqrt t} ν)
    (hpolar : (∫ w in {w : E | ‖z+w‖ ≤ Real.sqrt t}, (1/‖z+w‖^2) ∂ν) ≤ V*t^(N-1)) :
    (∫ w, ρ w / ‖z+w‖^2 ∂ν) ≤ (D*V+1)/t := by
  let S : Set E := {w | ‖z+w‖ ≤ Real.sqrt t}
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_const.add continuous_id).norm continuous_const).measurableSet
  rw [← integral_add_compl hS hprod]
  have hnear : (∫ w in S, ρ w / ‖z+w‖^2 ∂ν) ≤ D*V/t := calc
    _ ≤ ∫ w in S, (D/t^N)*(1/‖z+w‖^2) ∂ν := by
      apply setIntegral_mono_on hprod.integrableOn (hlocal.const_mul _) hS
      intro w _
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hρmax w) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      have hconst : 0 ≤ D / t^N := div_nonneg hD (Real.rpow_nonneg ht.le _)
      apply (mul_le_mul_of_nonneg_left hpolar hconst).trans
      rw [Real.rpow_sub ht, Real.rpow_one]
      have hn : t^N ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp; rfl
  have hfar : (∫ w in Sᶜ, ρ w / ‖z+w‖^2 ∂ν) ≤ 1/t := calc
    _ ≤ ∫ w in Sᶜ, (1/t)*ρ w ∂ν := by
      apply setIntegral_mono_on hprod.integrableOn (hρint.integrableOn.const_mul _) hS.compl
      intro w hw
      have hw0 : Real.sqrt t < ‖z+w‖ := lt_of_not_ge hw
      have hs : t ≤ ‖z+w‖^2 := by
        nlinarith [Real.sq_sqrt ht.le, mul_nonneg (sub_nonneg.mpr hw0.le)
          (show 0 ≤ ‖z+w‖ + Real.sqrt t by positivity)]
      rw [mul_comm, mul_one_div]
      exact div_le_div_of_nonneg_left (hρ w) ht hs
    _ ≤ _ := by
      rw [integral_const_mul]
      have h := setIntegral_le_integral hρint (ae_of_all _ hρ) (s := Sᶜ)
      rw [hρmass] at h
      simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (1:ℝ)/t by positivity)
  calc
    _ ≤ D*V/t+1/t := add_le_add hnear hfar
    _ = _ := (add_div _ _ _).symm
end HardyShortTime
