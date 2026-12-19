import CHKPlanarCapacityUpper
open Set Filter Topology
open scoped ENNReal
namespace CHKClock

noncomputable def planarConstant := Real.sqrt 3*wedgeAngle
noncomputable def planarUpper (C R : ℝ) :=
  planarConstant/(Real.log R)+(3*planarConstant*C+reciprocalSquareMass.toReal)/(Real.log R)^2

theorem planarConstant_eq : planarConstant = Real.pi/Real.sqrt 3 := by
  have h3 : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold planarConstant wedgeAngle
  field_simp
  linear_combination hsq

theorem planar_trial_energy_bound {R C : ℝ} (hR : 1<R) (hC : 0≤C) (hT : PolarTrialRules R C) :
    coneEnergy (wedgeNodalSample R) ≤ ENNReal.ofReal (planarUpper C R) := by
  let U := wedgeNodalSample R
  have hL : 0<Real.log R := Real.log_pos hR
  have hp : 0≤planarConstant := by unfold planarConstant wedgeAngle; positivity
  have hk : 0≤wedgeAngle*((Real.log R)⁻¹+3*C/(Real.log R)^2) := by unfold wedgeAngle; positivity
  have hA := trial_annulus_energy_upper hR hC hT
  have hB := sampled_axis_bound hR
  rw [full_planar_energy_identity]
  change ENNReal.ofReal (Real.sqrt 3)*triangleSum U +
    (2:ℝ≥0∞)⁻¹*((∑' x,edgeH U x 0)+(∑' y,edgeV U 0 y)) ≤ _
  rw [hT.triangleAssembly]
  refine (add_le_add (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hA) _)
    (mul_le_mul_left' hB _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (inv_nonneg.2 hL.le),
    ← ENNReal.ofReal_toReal reciprocalSquareMass_finite,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hL.le) 2),
    ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) hk)
      (mul_nonneg (pow_nonneg (inv_nonneg.2 hL.le) 2) ENNReal.toReal_nonneg)]
  congr 1
  unfold planarUpper planarConstant
  ring

noncomputable def planarLower (C R : ℝ) :=
  planarConstant*(1-6*Real.sqrt (planarUpper C R))^2 / Real.log ((R+1)/2)

set_option maxHeartbeats 800000 in
theorem planar_capacity_two_bounds {R C : ℝ} (hR : 1<R) (hC : 0≤C)
    (hs : 0≤1-6*Real.sqrt (planarUpper C R))
    (hT : PolarTrialRules R C)
    (hP : ∀ u, grounded R u → coneEnergy u≠⊤ → PolarRayRules u 2 (R+1)) :
    ENNReal.ofReal (planarLower C R) ≤ coneCapacity 2 R ∧
      coneCapacity 2 R ≤ ENNReal.ofReal (planarUpper C R) := by
  have ht := planar_trial_energy_bound hR hC hT
  have hg := actual_radial_sample_grounded hR
  have hLR := Real.log_pos hR
  have hU : 0≤planarUpper C R := by unfold planarUpper planarConstant wedgeAngle; positivity
  have hlog : 0<Real.log ((R+1)/2) := Real.log_pos ((one_lt_div (by norm_num)).2 (by linarith))
  have hpc : 0≤planarConstant := by unfold planarConstant wedgeAngle; positivity
  have hbound (u : ConeNode 2→ℝ) (hu : grounded R u) (hf : coneEnergy u≠⊤)
      (hsmall : (coneEnergy u).toReal≤planarUpper C R) :
      planarLower C R ≤ (coneEnergy u).toReal := by
    have hsqrt := Real.sqrt_le_sqrt hsmall
    have hgood : 1-6*Real.sqrt (planarUpper C R) ≤ 1-6*Real.sqrt (coneEnergy u).toReal := by linarith
    have hh0 := hs.trans hgood
    have hw := lower_nonnegative_trace_energy hR hu hf hh0 (hP u hu hf)
    have hh := pow_le_pow_left₀ hs hgood 2
    unfold planarLower
    have hh1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hpc) hlog.le
    exact hh1.trans hw
  have hf : coneEnergy (wedgeNodalSample R)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hUt := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal hU] at hUt
  have hLU := (hbound _ hg hf hUt).trans hUt
  unfold coneCapacity
  refine ⟨?_,?_⟩
  · apply le_iInf
    intro u
    by_cases hu : coneEnergy u.val=⊤
    · simp [hu]
    have hh : planarLower C R ≤ (coneEnergy u.val).toReal := by
      by_cases hS : (coneEnergy u.val).toReal≤planarUpper C R
      · exact hbound u.val u.property hu hS
      · exact hLU.trans (le_of_not_ge hS)
    simpa [ENNReal.ofReal_toReal hu] using ENNReal.ofReal_le_ofReal hh
  · let v : {f : ConeNode 2→ℝ // grounded R f} := ⟨wedgeNodalSample R,hg⟩
    exact (iInf_le (fun u : {f : ConeNode 2→ℝ // grounded R f} => coneEnergy u.val) v).trans ht

end CHKClock
