import ScottLpFirstVariationScalar

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

theorem sc_dualLp_sum_norm_power_integrable (u v:ScottDualLp):
    Integrable (fun x:X=>(|u x|+|v x|)^((5:ℝ)/2)) volume:=by
  have H:=((Lp.memLp u).norm.add (Lp.memLp v).norm).integrable_norm_rpow
    (by norm_num:ENNReal.ofReal (5/2:ℝ)≠0) (by simp:ENNReal.ofReal (5/2:ℝ)≠⊤)
  rw [show (ENNReal.ofReal (5/2:ℝ)).toReal=5/2 by norm_num] at H
  convert H using 1
  funext x
  simp only [Pi.add_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)))]

/-- Differentiate the actual Lp norm-power integral along a real line.
The derivative is dominated by the integrable sum-norm power. -/
theorem sc_dualLp_norm_power_first_variation (u v:ScottDualLp):
    HasDerivAt (fun t:ℝ=>‖u+t • v‖^((5:ℝ)/2)/(5/2))
      (∫ x:X,u x*|u x|^((1:ℝ)/2)*v x) 0:=by
  let A:ℝ→X→ℝ:=fun t x=>|u x+t*v x|^((5:ℝ)/2)/(5/2)
  let A':ℝ→X→ℝ:=fun t x=>(u x+t*v x)*|u x+t*v x|^((1:ℝ)/2)*v x
  let bound:X→ℝ:=fun x=>(|u x|+|v x|)^((5:ℝ)/2)
  have mu:=Lp.aestronglyMeasurable u
  have mv:=Lp.aestronglyMeasurable v
  have mA:∀ t:ℝ,AEStronglyMeasurable (A t) volume:=by
    intro t
    have H:=mu.add (mv.const_mul t)
    have M:AEStronglyMeasurable (fun x:X=>|u x+t*v x|) volume:=H.norm
    have C:Continuous (fun y:ℝ=>y^((5:ℝ)/2)/(5/2)):=(Real.continuous_rpow_const (by norm_num)).div_const _
    exact C.comp_aestronglyMeasurable M
  have mA':AEStronglyMeasurable (A' 0) volume:=by
    have H: AEStronglyMeasurable (fun x:X=>|u x|^((1:ℝ)/2)) volume:=
      (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable mu.norm
    simpa [A',Pi.mul_apply] using (mu.mul H).mul mv
  have hA:Integrable (A 0) volume:=by
    simpa [A,Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using (sc_dualLp_integrable_power u).const_mul ((5/2:ℝ)⁻¹)
  have hbound:∀ᵐ x:X ∂volume,∀ t∈ball (0:ℝ) 1,‖A' t x‖≤bound x:=by
    refine Filter.Eventually.of_forall (fun x t ht=>?_ )
    have h:|t|≤1:=le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
    exact sc_scalar_dual_derivative_bound (u x) (v x) t h
  have hd:∀ᵐ x:X ∂volume,∀ t∈ball (0:ℝ) 1,HasDerivAt (fun s=>A s x) (A' t x) t:=
    Filter.Eventually.of_forall (fun x t _=>sc_scalar_dual_potential_derivative (u x) (v x) t)
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num:0<(1:ℝ))
    (Filter.Eventually.of_forall mA) hA mA' hbound (sc_dualLp_sum_norm_power_integrable u v) hd
  have E:∀ t:ℝ,(∫ x:X,A t x)=‖u+t • v‖^((5:ℝ)/2)/(5/2):=by
    intro t
    rw [sc_dualLp_norm_power,←integral_div]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u (t • v),Lp.coeFn_smul t v] with x hx hy
    change |u x+t*v x|^((5:ℝ)/2)/(5/2)=‖(u+t • v) x‖^((5:ℝ)/2)/(5/2)
    rw [hx]
    simp only [Pi.add_apply]
    rw [show (t • v) x=t*v x from hy]
    rfl
  have H':HasDerivAt (fun t:ℝ=>∫ x:X,A t x) (∫ x:X,u x*|u x|^((1:ℝ)/2)*v x) 0:=by
    simpa [A'] using H.2
  rwa [show (fun t:ℝ=>∫ x:X,A t x)=(fun t:ℝ=>‖u+t • v‖^((5:ℝ)/2)/(5/2)) by funext t;exact E t] at H'

end
end ScottKinetic
#print axioms ScottKinetic.sc_dualLp_sum_norm_power_integrable
#print axioms ScottKinetic.sc_dualLp_norm_power_first_variation
