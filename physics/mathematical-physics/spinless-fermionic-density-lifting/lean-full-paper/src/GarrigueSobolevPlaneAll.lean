import GarrigueSobolevInterpolation

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem sobolev_plane_integral_even (hd : Module.finrank ℝ E = 2)
    {u : E→H} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (n : ℕ) :
    (∫⁻ x, ‖u x‖ₑ ^ (2*((n+1:ℕ):ℝ)) ∂μ) ≤
      (planePowerConstant μ n : ℝ≥0∞) ^ (2:ℝ) *
      (max (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)) ^ (2*((n+1:ℕ):ℝ)) := by
  have h := sobolev_plane_integer_powers μ hd hu hc n
  have he := plane_power_integral_eq μ (u:=u) ((n+1:ℕ):ℝ≥0) (by positivity)
  push_cast at he h ⊢
  rw [← he] at h
  have h' := (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)).mpr h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h'
  simpa only [inv_mul_cancel₀ (by norm_num : (2:ℝ)≠0), ENNReal.rpow_one, mul_comm ((n:ℝ)+1)] using h'

theorem sobolev_plane_all_powers (hd : Module.finrank ℝ E = 2) (r : ℝ) (hr : 2 < r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : E→H, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫⁻ x, ‖u x‖ₑ ^ r ∂μ) ≤ C *
        (max (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)) ^ r := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  let b : ℝ := 2*((n+1:ℕ):ℝ)
  have hb : r < b := by dsimp [b]; push_cast; linarith
  let t := (b-r)/(b-2)
  have ht : 0<t := div_pos (sub_pos.mpr hb) (by linarith)
  have ht1 : t<1 := (div_lt_one (by linarith : 0 < b-2)).mpr (by linarith)
  have htr : t*2+(1-t)*b=r := by
    dsimp [t]; field_simp [show b-2≠0 by linarith]; ring
  let C := (planePowerConstant μ n : ℝ≥0∞) ^ (2*(1-t):ℝ)
  refine ⟨C,?_,?_⟩
  · dsimp [C]; exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top
  intro u hu hc
  let R := max (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)
  have h2 : (∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂μ) ≤ R^(2:ℝ) := by
    simpa [planePowerConstant,R] using sobolev_plane_integral_even μ hd hu hc 0
  have hbnd : (∫⁻ x, ‖u x‖ₑ ^ b ∂μ) ≤ (planePowerConstant μ n : ℝ≥0∞) ^ (2:ℝ) * R ^ b :=
    sobolev_plane_integral_even μ hd hu hc n
  have h := lintegral_power_interpolate μ hu.continuous.aestronglyMeasurable
      (a:=2) (b:=b) (t:=t) (by norm_num) (by linarith) ht ht1
  rw [htr] at h
  refine h.trans ?_
  calc
    _ ≤ (R^(2:ℝ))^t * ((planePowerConstant μ n : ℝ≥0∞)^(2:ℝ)*R^b)^(1-t) :=
      mul_le_mul' (ENNReal.rpow_le_rpow h2 ht.le)
        (ENNReal.rpow_le_rpow hbnd (by linarith))
    _ = C * R^r := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg (by linarith : 0≤b) (by linarith : 0≤1-t))]
      congr 1
      congr 1
      linarith [htr]

#print axioms sobolev_plane_integral_even
#print axioms sobolev_plane_all_powers
end GarrigueFull
