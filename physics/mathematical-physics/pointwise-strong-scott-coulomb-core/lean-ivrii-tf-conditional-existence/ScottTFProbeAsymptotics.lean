import ScottTFScreenProbeContinuity

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

theorem tf_dilated_probe_bound {r:ℝ}(hr:0<r)(x:X):
    0≤tfDilatedProbe r x ∧ tfDilatedProbe r x≤unitVolume*tfDiffuseTrial 1 r x:=by
  have hr3:0<r^3:=by positivity
  refine ⟨mul_nonneg (inv_nonneg.mpr hr3.le) (tf_probe_nonneg _),?_⟩
  by_cases hx:x∈ball (0:X) r
  · unfold tfDilatedProbe tfDiffuseTrial
    rw [indicator_of_mem hx]
    calc
      _≤(r^3)⁻¹*1:=mul_le_mul_of_nonneg_left (tf_probe_le_one _) (inv_nonneg.mpr hr3.le)
      _=_:=by field_simp [unitVolume_pos.ne',hr.ne']
  · have hn:r≤‖x‖:=by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hx
    have H:1≤‖r⁻¹ • x‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      calc
        _=r⁻¹*r:=by field_simp [hr.ne']
        _≤_:=mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hr.le)
    rw [tfDilatedProbe,tf_probe_zero H,mul_zero]
    exact mul_nonneg unitVolume_pos.le (tf_diffuse_trial_nonneg (by norm_num) hr x)

theorem tf_dilated_probe_admissible {r:ℝ}(hr:0<r):TFDensity (tfDilatedProbe r):=by
  let g:=tfDiffuseTrial 1 r
  have hgI:Integrable g:=tf_diffuse_trial_integrable 1 r
  have hgLp:MemLp g (ENNReal.ofReal (5/3:ℝ)) volume:=tf_diffuse_trial_Lp (by norm_num) hr
  have hmeas:Measurable (tfDilatedProbe r):=measurable_const.mul (tf_probe_continuous.measurable.comp (measurable_const.smul measurable_id))
  refine ⟨fun x=>(tf_dilated_probe_bound hr x).1,hmeas,?_,?_⟩
  · apply (hgI.const_mul unitVolume).mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (tf_dilated_probe_bound hr x).1]
    exact (tf_dilated_probe_bound hr x).2
  · apply (hgLp.const_mul unitVolume).mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (tf_dilated_probe_bound hr x).1]
    exact (tf_dilated_probe_bound hr x).2

theorem tf_probe_scaled_screen_limit (x:X):
    Tendsto (fun r:ℝ=>r*tfScreen (tfDilatedProbe r) x) atTop (𝓝 (tfScreen tfScreenProbe 0)):=by
  have h: Tendsto (fun r:ℝ=>r⁻¹ • x) atTop (𝓝 (0:X)):=by
    simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=x))
  apply (tf_probe_screen_tendsto.comp h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (tf_probe_scaled_screen hr x).symm

theorem tf_probe_cross_limit {f:X→ℝ}(hf:TFDensity f):
    Tendsto (fun r:ℝ=>r*tfCross f (tfDilatedProbe r)) atTop
      (𝓝 (tfScreen tfScreenProbe 0*(∫ x,f x))):=by
  let C:=tfKineticNorm tfScreenProbe*tfNearConst+∫ y,tfScreenProbe y
  have HB:∀ x:X,0≤tfScreen tfScreenProbe x ∧ tfScreen tfScreenProbe x≤C:=by
    intro x
    simpa [C] using (tf_screen_near_far tfScreenProbe tf_probe_admissible.nonneg tf_probe_admissible.meas
      tf_probe_admissible.int tf_probe_admissible.lp (R:=1) (by norm_num) x).2
  have hm:∀ᶠ r:ℝ in atTop,AEStronglyMeasurable (fun x:X=>f x*tfScreen tfScreenProbe (r⁻¹ • x)) volume:=
    Filter.Eventually.of_forall (fun r=>(hf.meas.mul ((tf_screen_measurable tfScreenProbe tf_probe_admissible.meas).comp (measurable_const.smul measurable_id))).aestronglyMeasurable)
  have hbound:∀ᶠ r:ℝ in atTop,∀ᵐ x:X ∂volume,‖f x*tfScreen tfScreenProbe (r⁻¹ • x)‖≤C*f x:=by
    filter_upwards with r
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg x) (HB _).1),mul_comm C]
    exact mul_le_mul_of_nonneg_left (HB _).2 (hf.nonneg x)
  have hlim:∀ᵐ x:X ∂volume,Tendsto (fun r:ℝ=>f x*tfScreen tfScreenProbe (r⁻¹ • x)) atTop (𝓝 (f x*tfScreen tfScreenProbe 0)):=by
    filter_upwards with x
    have h:Tendsto (fun r:ℝ=>r⁻¹ • x) atTop (𝓝 (0:X)):=by
      simpa only [zero_smul] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=x))
    exact tendsto_const_nhds.mul (tf_probe_screen_tendsto.comp h)
  have H:=tendsto_integral_filter_of_dominated_convergence (fun x=>C*f x) hm hbound (hf.int.const_mul C) hlim
  have HE:(∫ x,f x*tfScreen tfScreenProbe 0)=tfScreen tfScreenProbe 0*(∫ x,f x):=by
    rw [show (fun x=>f x*tfScreen tfScreenProbe 0)=fun x=>tfScreen tfScreenProbe 0*f x by funext x;ring,integral_const_mul]
  rw [HE] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [tfCross,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show r*(f x*tfScreen (tfDilatedProbe r) x)=f x*(r*tfScreen (tfDilatedProbe r) x) by ring,tf_probe_scaled_screen hr]

theorem tf_probe_nuclear_limit {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ):
    Tendsto (fun r:ℝ=>r*tfNuclearEnergy R α Z (tfDilatedProbe r)) atTop
      (𝓝 (tfScreen tfScreenProbe 0*(∑ j,α j*Z))):=by
  have H:∀ j:Fin M,Tendsto (fun r:ℝ=>α j*Z*(r*tfScreen (tfDilatedProbe r) (R j))) atTop
    (𝓝 (α j*Z*tfScreen tfScreenProbe 0)):=fun j=>tendsto_const_nhds.mul (tf_probe_scaled_screen_limit (R j))
  have Hs:=tendsto_finset_sum Finset.univ (fun j _=>H j)
  have E:(∑ j,α j*Z*tfScreen tfScreenProbe 0)=tfScreen tfScreenProbe 0*(∑ j,α j*Z):=by rw [←Finset.sum_mul,mul_comm]
  rw [E] at Hs
  apply Hs.congr'
  filter_upwards with r
  unfold tfNuclearEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>by ring)

end
end ScottKinetic
#print axioms ScottKinetic.tf_dilated_probe_bound
#print axioms ScottKinetic.tf_dilated_probe_admissible
#print axioms ScottKinetic.tf_probe_scaled_screen_limit
#print axioms ScottKinetic.tf_probe_cross_limit
#print axioms ScottKinetic.tf_probe_nuclear_limit
