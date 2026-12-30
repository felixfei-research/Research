import IwaniecActualLpDualTestCutoff
set_option maxHeartbeats 2700000
noncomputable section
open MeasureTheory Filter Set Metric Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {V E:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem actual_Lp_dual_cutoff_exhaustive (u:V→E) (x:V) : ∃ j:ℕ,x∈actualLpDualCutoffSet u j := by
  obtain ⟨j,hj⟩:=exists_nat_gt (max ‖x‖ ‖u x‖)
  exact ⟨j,by
    constructor
    · rw [mem_closedBall,dist_zero_right];exact (le_max_left _ _).trans hj.le
    · exact (le_max_right _ _).trans hj.le⟩

theorem actual_Lp_dual_cutoff_monotone (u:V→E) : Monotone (actualLpDualCutoffSet u) := by
  intro i j hij x hx
  have h:(i:ℝ)≤j:=by exact_mod_cast hij
  exact ⟨closedBall_subset_closedBall h hx.1,hx.2.trans h⟩

theorem actual_Lp_dual_cutoff_power_lintegral (u:V→E) (hu:Measurable u) (p:ℝ) (hp:0<p) :
    (∫⁻ x,‖u x‖ₑ^p) = ⨆ j:ℕ,ENNReal.ofReal (∫ x,actualLpDualPower p u j x) := by
  let F (j:ℕ)(x:V):ℝ≥0∞:=ENNReal.ofReal (actualLpDualPower p u j x)
  have hFmeas (j:ℕ):Measurable (F j):=ENNReal.measurable_ofReal.comp
    (((measurable_norm.comp hu).pow_const p).indicator (actual_Lp_dual_cutoff_measurable u hu j))
  have hmono:Monotone F:=by
    intro i j hij x
    by_cases hi:x∈actualLpDualCutoffSet u i
    · have hj:=actual_Lp_dual_cutoff_monotone u hij hi
      simp [F,actualLpDualPower,hi,hj]
    · simp [F,actualLpDualPower,hi]
  have hsup (x:V): (⨆ j:ℕ,F j x)=‖u x‖ₑ^p := by
    obtain ⟨j,hj⟩:=actual_Lp_dual_cutoff_exhaustive u x
    have hEq:F j x=‖u x‖ₑ^p := by
      rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      simp [F,actualLpDualPower,hj]
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases hi:x∈actualLpDualCutoffSet u i
      · rw [←hEq]
        simp [F,actualLpDualPower,hi,hj]
      · simp [F,actualLpDualPower,hi]
    · rw [←hEq]
      exact le_iSup (fun j=>F j x) j
  simp_rw [←hsup]
  rw [lintegral_iSup hFmeas hmono]
  congr 1
  funext j
  exact (ofReal_integral_eq_lintegral_ofReal (actual_Lp_dual_power_integrable u hu p hp.le j)
    (Eventually.of_forall (actual_Lp_dual_power_nonnegative p u j))).symm

theorem actual_Lp_from_cutoff_power_bound (u:V→E) (hu:Measurable u) (p:ℝ) (hp:0<p)
    (M:ℝ) (hM:0≤M) (hB:∀ j:ℕ,(∫ x,actualLpDualPower p u j x)^(1/p)≤M) :
    ∃ h:MemLp u (ENNReal.ofReal p) volume, ‖h.toLp u‖≤M := by
  have hBd (j:ℕ): (∫ x,actualLpDualPower p u j x)≤M^p := by
    have hA:0≤∫ x,actualLpDualPower p u j x:=integral_nonneg (actual_Lp_dual_power_nonnegative p u j)
    have h:=Real.rpow_le_rpow (Real.rpow_nonneg hA _) (hB j) hp.le
    rw [←Real.rpow_mul hA,one_div_mul_cancel hp.ne',Real.rpow_one] at h
    exact h
  have hL:(∫⁻ x,‖u x‖ₑ^p)≤ENNReal.ofReal (M^p) := by
    rw [actual_Lp_dual_cutoff_power_lintegral u hu p hp]
    exact iSup_le (fun j=>ENNReal.ofReal_le_ofReal (hBd j))
  have hp0:ENNReal.ofReal p≠0:=by simp [hp]
  let h:MemLp u (ENNReal.ofReal p) volume:=⟨hu.aestronglyMeasurable,by
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hL.trans_lt ENNReal.ofReal_lt_top).ne⟩
  refine ⟨h,?_⟩
  rw [Lp.norm_toLp,eLpNorm_eq_lintegral_rpow_enorm hp0 ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  have hR := ENNReal.rpow_le_rpow hL (by positivity:0≤1/p)
  rw [←ENNReal.ofReal_rpow_of_nonneg hM hp.le,←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one] at hR
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR).trans_eq (ENNReal.toReal_ofReal hM)

#print axioms IwaniecMartin.actual_Lp_dual_cutoff_exhaustive
#print axioms IwaniecMartin.actual_Lp_dual_cutoff_monotone
#print axioms IwaniecMartin.actual_Lp_dual_cutoff_power_lintegral
#print axioms IwaniecMartin.actual_Lp_from_cutoff_power_bound
end IwaniecMartin
