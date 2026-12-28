import ScottLpClarksonScalar

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
abbrev ScottDualLp:=MeasureTheory.Lp ℝ (ENNReal.ofReal (5/2:ℝ)) (volume:Measure X)
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

theorem sc_dualLp_integrable_power (u:ScottDualLp):
    Integrable (fun x:X=>‖u x‖^((5:ℝ)/2)) volume:=by
  have H:=(Lp.memLp u).integrable_norm_rpow (by norm_num:ENNReal.ofReal (5/2:ℝ)≠0) (by simp:ENNReal.ofReal (5/2:ℝ)≠⊤)
  have hq:(ENNReal.ofReal (5/2:ℝ)).toReal=5/2:=by norm_num
  rw [hq] at H
  exact H

theorem sc_dualLp_norm_power (u:ScottDualLp):
    ‖u‖^((5:ℝ)/2)=∫ x:X,‖u x‖^((5:ℝ)/2):=by
  rw [Lp.norm_def,eLpNorm_eq_lintegral_rpow_enorm (by norm_num:ENNReal.ofReal (5/2:ℝ)≠0) (by simp:ENNReal.ofReal (5/2:ℝ)≠⊤)]
  rw [←ENNReal.toReal_rpow]
  have hq:(ENNReal.ofReal (5/2:ℝ)).toReal=5/2:=by norm_num
  rw [hq,←Real.rpow_mul ENNReal.toReal_nonneg]
  rw [show 1/((5:ℝ)/2)*(5/2)=1 by norm_num,Real.rpow_one]
  have H: (fun x:X=>‖u x‖ₑ^((5:ℝ)/2))=fun x=>ENNReal.ofReal (‖u x‖^((5:ℝ)/2)):=by
    funext x
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [H,←integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall (fun x=>Real.rpow_nonneg (norm_nonneg _) _)
  · exact (sc_dualLp_integrable_power u).aestronglyMeasurable

/-- Actual L^(5/2) Clarkson midpoint contraction. Uses only scalar
inequality and actual quotient representatives, not an assumed uniformly
convex Lp instance. -/
theorem sc_dualLp_clarkson_midpoint (u v:ScottDualLp):
    ‖(1/2:ℝ) • (u+v)‖^((5:ℝ)/2)+‖(1/2:ℝ) • (u-v)‖^((5:ℝ)/2)≤
      (‖u‖^((5:ℝ)/2)+‖v‖^((5:ℝ)/2))/2:=by
  simp_rw [sc_dualLp_norm_power]
  let a:ScottDualLp:=(1/2:ℝ) • (u+v)
  let b:ScottDualLp:=(1/2:ℝ) • (u-v)
  have ha:=Lp.coeFn_smul (1/2:ℝ) (u+v)
  have hb:=Lp.coeFn_smul (1/2:ℝ) (u-v)
  have hp:=Lp.coeFn_add u v
  have hm:=Lp.coeFn_sub u v
  have H:∀ᵐ x:X ∂volume,‖a x‖^((5:ℝ)/2)+‖b x‖^((5:ℝ)/2)≤
       (1/2:ℝ)*(‖u x‖^((5:ℝ)/2)+‖v x‖^((5:ℝ)/2)):=by
    filter_upwards [ha,hb,hp,hm] with x hx hy hs ht
    change ‖((1/2:ℝ) • (u+v)) x‖^((5:ℝ)/2)+‖((1/2:ℝ) • (u-v)) x‖^((5:ℝ)/2)≤_
    rw [hx,hy]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show (u+v) x=u x+v x from hs,show (u-v) x=u x-v x from ht]
    simp only [Real.norm_eq_abs]
    rw [show (1/2:ℝ)*(u x+v x)=(u x+v x)/2 by ring,show (1/2:ℝ)*(u x-v x)=(u x-v x)/2 by ring]
    exact (sc_scalar_clarkson_midpoint (u x) (v x)).trans_eq (by ring)
  have HH:=integral_mono_ae ((sc_dualLp_integrable_power a).add (sc_dualLp_integrable_power b))
    (((sc_dualLp_integrable_power u).add (sc_dualLp_integrable_power v)).const_mul (1/2:ℝ)) H
  simp only [Pi.add_apply] at HH

  rw [integral_add (sc_dualLp_integrable_power a) (sc_dualLp_integrable_power b),integral_const_mul,
    integral_add (sc_dualLp_integrable_power u) (sc_dualLp_integrable_power v)] at HH
  change (∫ x:X,‖a x‖^((5:ℝ)/2))+(∫ x:X,‖b x‖^((5:ℝ)/2))≤_
  exact HH.trans_eq (by ring)

end
end ScottKinetic
#print axioms ScottKinetic.sc_dualLp_norm_power
#print axioms ScottKinetic.sc_dualLp_clarkson_midpoint
