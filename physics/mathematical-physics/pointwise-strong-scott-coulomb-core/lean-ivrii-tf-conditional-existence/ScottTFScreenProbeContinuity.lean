import ScottTFScreenProbe

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

theorem tf_probe_screen_translate (x:X):
    tfScreen tfScreenProbe x=∫ y,tfScreenProbe (y+x)/‖y‖:=by
  let g:=fun y:X=>tfScreenProbe y/dist x y
  have H:=affine_integral_scaling g (a:=1) (by norm_num) (-x)
  simp only [one_smul,sub_neg_eq_add,one_pow,inv_one] at H
  change (∫ y,g y)=_
  rw [←H]
  apply integral_congr_ae
  filter_upwards with y
  unfold g
  congr 1
  rw [dist_eq_norm]
  have E:x-(y+x)= -y:=by abel
  rw [E,norm_neg]

theorem tf_probe_screen_tendsto : Tendsto (tfScreen tfScreenProbe) (𝓝 (0:X)) (𝓝 (tfScreen tfScreenProbe 0)):=by
  let g:=tfDiffuseTrial 1 2
  let C:=unitVolume*8
  let B:=fun y:X=>C*(g y/dist (0:X) y)
  have hgN:=tf_diffuse_trial_nonneg (N:=1) (r:=2) (by norm_num) (by norm_num)
  have hI:Integrable B:=((tf_screen_near_far g hgN (tf_diffuse_trial_measurable 1 2)
    (tf_diffuse_trial_integrable 1 2) (tf_diffuse_trial_Lp (by norm_num) (by norm_num))
    (R:=1) (by norm_num) (0:X)).1).const_mul C
  have HE:∀ x:X,tfScreen tfScreenProbe x=∫ y,tfScreenProbe (y+x)/‖y‖:=tf_probe_screen_translate
  rw [HE 0]
  have hbound:∀ᶠ x:X in 𝓝 (0:X), ∀ᵐ y:X ∂volume, ‖tfScreenProbe (y+x)/‖y‖‖≤B y:=by
    filter_upwards [Metric.ball_mem_nhds (0:X) (by norm_num:0<(1:ℝ))] with x hx
    filter_upwards with y
    rw [Metric.mem_ball,dist_zero_right] at hx
    rw [Real.norm_of_nonneg (div_nonneg (tf_probe_nonneg _) (norm_nonneg _))]
    have hC:0≤C:=mul_nonneg unitVolume_pos.le (by norm_num)
    by_cases hy:y∈ball (0:X) 2
    · have Hg:g y=1/C:=by norm_num [g,C,tfDiffuseTrial,Set.indicator_of_mem hy]
      dsimp [B]
      rw [Hg,dist_zero_left]
      have E:C*(1/C/‖y‖)=1/‖y‖:=by
        have hc:C≠0:=mul_ne_zero unitVolume_pos.ne' (by norm_num)
        rw [←mul_div_assoc, mul_one_div_cancel hc]
      rw [E]
      exact div_le_div_of_nonneg_right (tf_probe_le_one _) (norm_nonneg _)
    · have hy2:2≤‖y‖:=by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hy
      have hh:1≤‖y+x‖:=by
        have hi:‖y‖≤‖y+x‖+‖x‖:=by
          have hh:=norm_add_le (y+x) (-x)
          simpa using hh
        linarith
      rw [tf_probe_zero hh,zero_div]
      exact mul_nonneg hC (div_nonneg (hgN y) dist_nonneg)
  have hlim:∀ᵐ y:X ∂volume,Tendsto (fun x:X=>tfScreenProbe (y+x)/‖y‖) (𝓝 (0:X)) (𝓝 (tfScreenProbe (y+0)/‖y‖)):=by
    filter_upwards with y
    exact (tf_probe_continuous.continuousAt.comp (continuous_const.add continuous_id).continuousAt).tendsto.div_const ‖y‖
  have hm:∀ᶠ x:X in 𝓝 (0:X), AEStronglyMeasurable (fun y:X=>tfScreenProbe (y+x)/‖y‖) volume:=
    Filter.Eventually.of_forall (fun x=>((tf_probe_continuous.measurable.comp (measurable_id.add measurable_const)).div measurable_norm).aestronglyMeasurable)
  have H:=tendsto_integral_filter_of_dominated_convergence B hm hbound hI hlim
  exact H.congr' (Filter.Eventually.of_forall (fun x=>(HE x).symm))


theorem tf_probe_screen_center_pos:0<tfScreen tfScreenProbe (0:X):=by
  let F:=fun y:X=>tfScreenProbe y/dist (0:X) y
  have hi:= (tf_screen_near_far tfScreenProbe tf_probe_admissible.nonneg tf_probe_admissible.meas
    tf_probe_admissible.int tf_probe_admissible.lp (R:=1) (by norm_num) (0:X)).1
  apply (integral_pos_iff_support_of_nonneg (fun y=>div_nonneg (tf_probe_nonneg y) dist_nonneg) hi).mpr
  let S:=ball (0:X) 1 \ {(0:X)}
  have hS:S⊆Function.support F:=by
    intro y hy
    have hyn:‖y‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hy.1
    exact (div_pos (lt_max_of_lt_right (by linarith)) (dist_pos.mpr (Ne.symm (by simpa using hy.2)))).ne'
  have hV:(volume:Measure X) S>0:=by
    have H:(volume:Measure X) (ball (0:X) 1)>0:=measure_ball_pos volume (0:X) (by norm_num)
    rw [show (volume:Measure X) S=(volume:Measure X) (ball (0:X) 1) by
      exact measure_diff_null (by simp)] 
    exact H
  exact hV.trans_le (measure_mono hS)

end
end ScottKinetic
#print axioms ScottKinetic.tf_probe_screen_translate
#print axioms ScottKinetic.tf_probe_screen_tendsto
#print axioms ScottKinetic.tf_probe_screen_center_pos
