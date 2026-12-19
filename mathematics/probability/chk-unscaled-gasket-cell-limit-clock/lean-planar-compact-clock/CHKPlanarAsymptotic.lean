import CHKPlanarCapacityLimit
import CHKPlanarTaylorTransfer
open Set Filter Topology
open scoped ENNReal
namespace CHKClock

theorem planar_upper_tendsto_zero (C : ℝ) :
    Tendsto (planarUpper C) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => (Real.log R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h' := (h.const_mul planarConstant).add
    ((h.pow 2).const_mul (3*planarConstant*C+reciprocalSquareMass.toReal))
  simpa only [planarUpper,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,div_eq_mul_inv,inv_pow]
    using h'

theorem scaled_planar_upper_tendsto (C : ℝ) :
    Tendsto (fun R : ℝ => planarUpper C R*Real.log R) atTop (𝓝 planarConstant) := by
  have h : Tendsto (fun R : ℝ => (Real.log R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h' := (h.const_mul (3*planarConstant*C+reciprocalSquareMass.toReal)).const_add planarConstant
  apply (show Tendsto (fun R : ℝ => planarConstant +
      (3*planarConstant*C+reciprocalSquareMass.toReal)*(Real.log R)⁻¹) atTop (𝓝 planarConstant)
    by simpa using h').congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hl : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  unfold planarUpper
  field_simp

theorem planar_annular_log_ratio :
    Tendsto (fun R : ℝ => Real.log ((R+1)/2)/Real.log R) atTop (𝓝 1) := by
  let d (R : ℝ) := (Real.log R-Real.log ((R+1)/2))/Real.log R
  have hh : Tendsto (fun R : ℝ => Real.log 2*(Real.log R)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log 2)
  have hb : ∀ᶠ R : ℝ in atTop,0≤d R ∧ d R≤Real.log 2*(Real.log R)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    have hr : 0<R := by linarith
    have ha : 0<(R+1)/2 := by positivity
    have hl : 0<Real.log R := Real.log_pos hR
    have h1 := Real.log_le_log ha (show (R+1)/2≤R by linarith)
    have h2 := Real.log_le_log (show 0<R/2 by positivity) (show R/2≤(R+1)/2 by linarith)
    rw [Real.log_div hr.ne' (by norm_num)] at h2
    dsimp [d]
    refine ⟨div_nonneg (by linarith) hl.le,?_⟩
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have hz : Tendsto d atTop (𝓝 0) := squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hh
  have hf := hz.const_sub (1:ℝ)
  rw [sub_zero] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hl : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  dsimp [d]
  field_simp
  ring

theorem scaled_planar_lower_tendsto (C : ℝ) :
    Tendsto (fun R : ℝ => planarLower C R*Real.log R) atTop (𝓝 planarConstant) := by
  have hs := (Real.continuous_sqrt.continuousAt.tendsto).comp (planar_upper_tendsto_zero C)
  have hpow := ((hs.const_mul (6:ℝ)).const_sub (1:ℝ)).pow 2
  have hh := (hpow.const_mul planarConstant).div planar_annular_log_ratio one_ne_zero
  simp only [Function.comp_apply,Real.sqrt_zero,mul_zero,sub_zero,one_pow,mul_one,div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  have hp : Real.log ((R+1)/2)≠0 := (Real.log_pos (by linarith)).ne'
  have hl : Real.log R ≠ 0 := (Real.log_pos hR).ne'
  change (planarConstant*(1-6*Real.sqrt (planarUpper C R))^2) /
    (Real.log ((R+1)/2)/Real.log R) = planarLower C R*Real.log R
  unfold planarLower
  field_simp

/-- The full logarithmic asymptotic for the actual triangular-cone vertex
capacity, with the exact published coefficient. The analytic prerequisites
are the finite-element polar assembly and local slope estimates. -/
theorem actual_planar_capacity_asymptotic {K : ℝ} (hK : 0≤K)
    (hTrial : ∀ᶠ R : ℝ in atTop, P1TrialGeometricBounds R K)
    (hRay : ∀ᶠ R : ℝ in atTop, ∀ u, grounded R u → coneEnergy u≠⊤ → PolarRayRules u 2 (R+1)) :
    Tendsto (fun R : ℝ => (coneCapacity 2 R).toReal*Real.log R)
      atTop (𝓝 (Real.pi/Real.sqrt 3)) := by
  let C := trialEnvelope K
  have hC : 0≤C := by dsimp [C,trialEnvelope]; positivity
  have hs := (Real.continuous_sqrt.continuousAt.tendsto).comp (planar_upper_tendsto_zero C)
  have hsm : ∀ᶠ R : ℝ in atTop,0≤1-6*Real.sqrt (planarUpper C R) := by
    have ht := hs.eventually_lt_const (show Real.sqrt 0<(1:ℝ)/6 by norm_num)
    exact ht.mono fun R h => by dsimp at h; linarith
  have hTwo : ∀ᶠ R : ℝ in atTop,
      planarLower C R*Real.log R ≤ (coneCapacity 2 R).toReal*Real.log R ∧
      (coneCapacity 2 R).toReal*Real.log R ≤ planarUpper C R*Real.log R := by
    filter_upwards [eventually_ge_atTop (3:ℝ),hTrial,hRay,hsm] with R hR ht hr hs'
    have hR1 : 1<R := by linarith
    have hL : 0<Real.log R := Real.log_pos hR1
    have ht' : PolarTrialRules R C := trial_rules_from_geometry hR hK ht
    obtain ⟨hleft,hright⟩ := planar_capacity_two_bounds hR1 hC hs' ht' hr
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hright
    have hLow := ENNReal.toReal_mono hf hleft
    have hUp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hright
    have hLnon : 0≤planarLower C R := by
      unfold planarLower planarConstant wedgeAngle
      have h := Real.log_pos (show 1<(R+1)/2 by linarith)
      positivity
    have hUnon : 0≤planarUpper C R := by unfold planarUpper planarConstant wedgeAngle; positivity
    rw [ENNReal.toReal_ofReal hLnon] at hLow
    rw [ENNReal.toReal_ofReal hUnon] at hUp
    exact ⟨mul_le_mul_of_nonneg_right hLow hL.le,mul_le_mul_of_nonneg_right hUp hL.le⟩
  rw [← planarConstant_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled_planar_lower_tendsto C)
    (scaled_planar_upper_tendsto C) (hTwo.mono fun _ h => h.1) (hTwo.mono fun _ h => h.2)
end CHKClock
