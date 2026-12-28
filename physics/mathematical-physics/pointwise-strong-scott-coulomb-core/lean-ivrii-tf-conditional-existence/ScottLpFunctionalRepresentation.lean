import ScottLpFirstVariationIntegral

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

theorem sc_dual_potential_minimizer_represents (F:ScottDualFunctional)(u:ScottDualLp)
    (h:∀ v:ScottDualLp,scDualPotential F u≤scDualPotential F v)(v:ScottDualLp):
    F v=∫ x:X,u x*|u x|^((1:ℝ)/2)*v x:=by
  have H:=sc_dualLp_norm_power_first_variation u v
  have hlin:HasDerivAt (fun t:ℝ=>F (u+t • v)) (F v) 0:=by
    have H' := ((hasDerivAt_id (0:ℝ)).mul_const (F v)).const_add (F u)
    simpa only [map_add,map_smul,smul_eq_mul,id,one_mul] using H'
  have HH:=H.sub hlin
  have hm:IsMinOn (fun t:ℝ=>scDualPotential F (u+t • v)) univ 0:=by
    rw [isMinOn_univ_iff]
    intro t
    simpa using h (u+t • v)
  have H0:=(hm.isLocalMin univ_mem).hasDerivAt_eq_zero (by exact HH)
  linarith

/-- The pointwise gradient of the q-power potential has the conjugate
p-power norm, including zeros, for q=5/2 and p=5/3. -/
theorem sc_dual_gradient_power (a:ℝ):
    ‖a*|a|^((1:ℝ)/2)‖^((5:ℝ)/3)=‖a‖^((5:ℝ)/2):=by
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have E : |a| * |a| ^ ((1:ℝ)/2)=|a|^((3:ℝ)/2):=by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num),Real.rpow_one]
  rw [E,←Real.rpow_mul (abs_nonneg _)]
  congr 1 <;> norm_num

/-- Actual real bounded functional on L^(5/2)(R³) is represented by a
measurable L^(5/3) function, using the attained minimizer and verified
dominated derivative; no Radon–Nikodym or reflexivity premise. -/
theorem sc_dual_functional_actual_density (F:ScottDualFunctional):
    ∃ f:X→ℝ,Measurable f ∧ MemLp f (ENNReal.ofReal (5/3:ℝ)) volume ∧
      ∀ v:ScottDualLp,F v=∫ x:X,f x*v x:=by
  obtain ⟨u,hu⟩:=sc_dual_potential_has_minimizer F
  let mu:=Lp.aestronglyMeasurable u
  let a:X→ℝ:=mu.mk (u: X→ℝ)
  have ha:Measurable a:=mu.stronglyMeasurable_mk.measurable
  have hae:(u:X→ℝ)=ᵐ[volume]a:=mu.ae_eq_mk
  let f:X→ℝ:=fun x=>a x*|a x|^((1:ℝ)/2)
  have hfm:Measurable f:=ha.mul ((Real.continuous_rpow_const (by norm_num)).measurable.comp (continuous_abs.measurable.comp ha))
  have hfin:= (hasFiniteIntegral_iff_norm _).mp (sc_dualLp_integrable_power u).hasFiniteIntegral
  have hfLin: (∫⁻ x:X,‖f x‖ₑ^((5:ℝ)/3))<⊤:=by
    have E:(fun x:X=>‖f x‖ₑ^((5:ℝ)/3))=ᵐ[volume]
        fun x=>ENNReal.ofReal ‖‖u x‖^((5:ℝ)/2)‖:=by
      filter_upwards [hae] with x hx
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      change ENNReal.ofReal (‖a x*|a x|^((1:ℝ)/2)‖^((5:ℝ)/3))=_
      rw [sc_dual_gradient_power,←hx,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rwa [lintegral_congr_ae E]
  have hfLp:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume:=by
    refine ⟨hfm.aestronglyMeasurable,?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num:ENNReal.ofReal (5/3:ℝ)≠0) (by simp:ENNReal.ofReal (5/3:ℝ)≠⊤)]
    rw [show (ENNReal.ofReal (5/3:ℝ)).toReal=5/3 by norm_num]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfLin.ne
  refine ⟨f,hfm,hfLp,?_⟩
  intro v
  rw [sc_dual_potential_minimizer_represents F u hu v]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  change u x*|u x|^((1:ℝ)/2)*v x=a x*|a x|^((1:ℝ)/2)*v x
  rw [hx]

end
end ScottKinetic
#print axioms ScottKinetic.sc_dual_potential_minimizer_represents
#print axioms ScottKinetic.sc_dual_gradient_power
#print axioms ScottKinetic.sc_dual_functional_actual_density
