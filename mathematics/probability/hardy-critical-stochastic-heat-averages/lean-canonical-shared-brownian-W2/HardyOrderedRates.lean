import HardyRateScaling
open Set MeasureTheory Metric
namespace HardyShortTime

noncomputable def normalization (d : ℕ) (R : ℝ) : ℝ := (R^(1-(d:ℝ)))^2

theorem normalization_volume (d : ℕ) {R V : ℝ} (hr : 0 < R) :
    normalization d R * (V*R^(d:ℝ)) = V*R^(2-(d:ℝ)) := by
  unfold normalization
  rw [pow_two,← Real.rpow_add hr]
  calc
    _ = V*(R^(1-(d:ℝ)+(1-(d:ℝ)))*R^(d:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring

theorem ordered_kernel_rate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (m : Measure E) [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (d : ℕ) (hd : 3 ≤ d) {R V A K P : ℝ} (hR : 2 ≤ R) (hV : 0 ≤ V)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (F : E → ℝ) (hF0 : ∀ z, 0 ≤ F z)
    (hFin : m (ball 0 R) ≠ ⊤) (hVol : m.real (ball 0 R) = V*R^(d:ℝ))
    (hI : IntegrableOn F (ball 0 (2*R)) m)
    (hFx : ∀ x ∈ ball 0 R, IntegrableOn (fun y => F (x-y)) (ball 0 R) m)
    (hDouble : IntegrableOn (fun x => ∫ y in ball 0 R,F (x-y) ∂m) (ball 0 R) m)
    (hLocal : (∫ z in ball 0 1,F z ∂m) ≤ A)
    (hPoint : ∀ z ∈ ball 0 (2*R) \ ball 0 1, F z ≤ K/‖z‖^4)
    (hTailI : IntegrableOn (fun z : E => K/‖z‖^4) (ball 0 (2*R) \ ball 0 1) m)
    (hPolar : (∫ z in ball 0 (2*R) \ ball 0 1, (K/‖z‖^4) ∂m) =
      K*P*(∫ r : ℝ in (1:ℝ)..(2*R), r^((d:ℝ)-5))) :
    normalization d R * (∫ x in ball 0 R, ∫ y in ball 0 R,F (x-y) ∂m ∂m) ≤
      (V*(2*A+2*(K*P)+(K*P)*2^((d:ℝ)-4)))*varianceRate d R := by
  have hr : 0 < R := by linarith
  have ho := double_ball_covariance_bound m F hF0 hI hFx hDouble hFin
  have hi := halo_covariance_integral m F hd hR hK hP hI hLocal hPoint hTailI hPolar
  have hn : 0 ≤ normalization d R := sq_nonneg _
  calc
    _ ≤ normalization d R * (m.real (ball 0 R) * (A+K*P*radialRate d R)) :=
      mul_le_mul_of_nonneg_left
        (ho.trans (mul_le_mul_of_nonneg_left hi (measureReal_nonneg))) hn
    _ = V*(R^(2-(d:ℝ))*(A+(K*P)*radialRate d R)) := by
      rw [hVol, ← mul_assoc, normalization_volume d hr]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (normalized_radial_rate d hd hR hA (mul_nonneg hK hP)) hV

end HardyShortTime
