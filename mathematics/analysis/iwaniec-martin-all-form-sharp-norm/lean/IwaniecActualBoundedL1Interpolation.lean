import IwaniecActualBoundedApproxClip
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace IwaniecMartin
variable {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ:Measure α}

theorem actual_enorm_power_bound {a C:ℝ≥0∞} (ha:a≤C) (hC:C≠⊤)
    (r:ℝ) (hr:1≤r) : a^r≤C^(r-1)*a := by
  by_cases hz:a=0
  · simp [hz,ENNReal.zero_rpow_of_pos (by linarith:0<r)]
  · have ht:a≠⊤ := ne_of_lt (ha.trans_lt hC.lt_top)
    calc
      _=a^((r-1)+1) := by congr 1 <;> ring
      _=a^(r-1)*a := by rw [ENNReal.rpow_add _ _ hz ht,ENNReal.rpow_one]
      _≤_ := mul_le_mul_right' (ENNReal.rpow_le_rpow ha (by linarith)) _

theorem actual_bounded_L1_power_bound (f:α→E) (C:ℝ≥0∞) (hC:C≠⊤)
    (hf:∀ x,‖f x‖ₑ≤C) (p:ℝ≥0∞) (hp:1≤p) (hpt:p≠⊤) :
    eLpNorm f p μ≤(C^(p.toReal-1)*eLpNorm f 1 μ)^(1/p.toReal) := by
  have hp0:p≠0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hp1:1≤p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt,eLpNorm_one_eq_lintegral_enorm,
    ←lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hC)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact lintegral_mono fun x=>actual_enorm_power_bound (hf x) hC p.toReal hp1

theorem actual_bounded_L1_interpolation_limit (f:ℕ→α→E) (C:ℝ≥0∞) (hC:C≠⊤)
    (hf:∀ j x,‖f j x‖ₑ≤C) (h1:Tendsto (fun j=>eLpNorm (f j) 1 μ) atTop (𝓝 0))
    (p:ℝ≥0∞) (hp:1≤p) (hpt:p≠⊤) :
    Tendsto (fun j=>eLpNorm (f j) p μ) atTop (𝓝 0) := by
  have hp0:p≠0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hpr:0<p.toReal:=ENNReal.toReal_pos hp0 hpt
  have hp1:1≤p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp
  have ht:C^(p.toReal-1)≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hC
  have hm := ENNReal.Tendsto.const_mul h1 (Or.inr ht)
  simp only [mul_zero] at hm
  have hr:= (ENNReal.continuous_rpow_const (y:=1/p.toReal)).continuousAt.tendsto.comp hm
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpr)] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _=>zero_le _)
    (fun j=>actual_bounded_L1_power_bound (f j) C hC (hf j) p hp hpt)

#print axioms IwaniecMartin.actual_enorm_power_bound
#print axioms IwaniecMartin.actual_bounded_L1_power_bound
#print axioms IwaniecMartin.actual_bounded_L1_interpolation_limit
end IwaniecMartin
