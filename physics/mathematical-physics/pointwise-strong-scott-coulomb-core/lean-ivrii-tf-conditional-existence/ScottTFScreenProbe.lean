import ScottTFRelaxedComplementarity

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

/-- A continuous compact radial probe; no exact normalization is needed. -/
def tfScreenProbe (x:X):ℝ:=max 0 (1-‖x‖)

theorem tf_probe_continuous:Continuous tfScreenProbe:=continuous_const.max (continuous_const.sub continuous_norm)
theorem tf_probe_nonneg (x:X):0≤tfScreenProbe x:=le_max_left _ _
theorem tf_probe_le_one (x:X):tfScreenProbe x≤1:=max_le (by norm_num) (by linarith [norm_nonneg x])
theorem tf_probe_zero {x:X}(h:1≤‖x‖):tfScreenProbe x=0:=max_eq_left (by linarith)

theorem tf_probe_admissible:TFDensity tfScreenProbe:=by
  let g:=tfDiffuseTrial 1 1
  have hg:∀ x,0≤g x:=tf_diffuse_trial_nonneg (by norm_num) (by norm_num)
  have hgI:Integrable g:=tf_diffuse_trial_integrable 1 1
  have hgLp:MemLp g (ENNReal.ofReal (5/3:ℝ)) volume:=tf_diffuse_trial_Lp (by norm_num) (by norm_num)
  have hB:∀ x:X,tfScreenProbe x≤unitVolume*g x:=by
    intro x
    by_cases hx:x∈ball (0:X) 1
    · have HE:g x=1/unitVolume:=by simp [g,tfDiffuseTrial,Set.indicator_of_mem hx]
      rw [HE,mul_one_div_cancel unitVolume_pos.ne']
      exact tf_probe_le_one x
    · have hn:1≤‖x‖:=by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hx
      rw [tf_probe_zero hn]
      exact mul_nonneg unitVolume_pos.le (hg x)
  refine ⟨tf_probe_nonneg,tf_probe_continuous.measurable,?_,?_⟩
  · apply (hgI.const_mul unitVolume).mono' tf_probe_continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (tf_probe_nonneg x)]
    exact hB x
  · apply (hgLp.const_mul unitVolume).mono' tf_probe_continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (tf_probe_nonneg x)]
    exact hB x

/-- The physical screening of a dilated probe has the exact Coulomb
scaling, with the power -1 (not a norm-based upper estimate). -/
def tfDilatedProbe (r:ℝ)(x:X):ℝ:=(r^3)⁻¹*tfScreenProbe (r⁻¹ • x)

theorem tf_probe_scaled_screen {r:ℝ}(hr:0<r)(x:X):
    r*tfScreen (tfDilatedProbe r) x=tfScreen tfScreenProbe (r⁻¹ • x):=by
  let g:=fun y:X=>tfScreenProbe y/dist (r⁻¹ • x) y
  have H:=affine_integral_scaling g (a:=r⁻¹) (inv_pos.mpr hr) (0:X)
  simp only [sub_zero,smul_eq_mul] at H
  have hh:(fun y:X=>tfDilatedProbe r y/dist x y)=fun y=> (r^4)⁻¹*g (r⁻¹ • y):=by
    funext y
    unfold tfDilatedProbe g
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    by_cases h:dist x y=0
    · simp [h]
    · field_simp [hr.ne',h]
      <;> ring
  unfold tfScreen
  rw [hh,integral_const_mul,H]
  change r*((r^4)⁻¹*((r⁻¹^3)⁻¹*(∫ y,g y)))=∫ y,g y
  field_simp [hr.ne']
  <;> ring

end
end ScottKinetic
#print axioms ScottKinetic.tf_probe_admissible
#print axioms ScottKinetic.tf_probe_scaled_screen
