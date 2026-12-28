import ScottTFWeakScreen

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

theorem tf_kinetic_integrable {f:X→ℝ}(hf:TFDensity f):
    Integrable (fun x:X=>f x^((5:ℝ)/3)):=by
  simpa [Real.norm_of_nonneg (hf.nonneg _),ENNReal.toReal_ofReal (by norm_num:(0:ℝ)≤5/3)] using (hf.lp.integrable_norm_rpow (by simp) (by simp))

theorem tf_kinetic_power_test {f:X→ℝ}(hf:TFDensity f):
    MemLp (fun x=>f x^((2:ℝ)/3)) (ENNReal.ofReal (5/2:ℝ)) volume:=by
  apply (integrable_norm_rpow_iff (hf.meas.pow_const _).aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).mp
  have E:(fun x:X=>‖f x^((2:ℝ)/3)‖^((ENNReal.ofReal (5/2:ℝ)).toReal))=fun x=>f x^((5:ℝ)/3):=by
    funext x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf.nonneg x) _),ENNReal.toReal_ofReal (by norm_num),
      ←Real.rpow_mul (hf.nonneg x)]
    congr 1;ring
  rw [E]
  exact tf_kinetic_integrable hf

/-- The sharp global supporting affine functional of the actual TF
kinetic energy, obtained directly from Young's inequality. -/
theorem tf_kinetic_affine_lower {f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g):
    (5/3:ℝ)*(∫ x,g x*f x^((2:ℝ)/3))-(2/3:ℝ)*(∫ x,f x^((5:ℝ)/3))≤∫ x,g x^((5:ℝ)/3):=by
  have hp:∀ x:X,(5/3:ℝ)*(g x*f x^((2:ℝ)/3))-(2/3:ℝ)*(f x^((5:ℝ)/3))≤g x^((5:ℝ)/3):=by
    intro x
    have h:=Real.young_inequality_of_nonneg (hg.nonneg x) (Real.rpow_nonneg (hf.nonneg x) ((2:ℝ)/3))
      ((Real.holderConjugate_iff.mpr (by norm_num)):(5/3:ℝ).HolderConjugate (5/2:ℝ))
    rw [←Real.rpow_mul (hf.nonneg x),show (2:ℝ)/3*(5/2)=5/3 by ring] at h
    linarith
  have hi:Integrable (fun x=>g x*f x^((2:ℝ)/3)):=by
    simpa [mul_comm] using tf_power_cross_integrable hf hg
  have H:=integral_mono ((hi.const_mul (5/3:ℝ)).sub ((tf_kinetic_integrable hf).const_mul (2/3:ℝ)))
    (tf_kinetic_integrable hg) hp
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hi.const_mul (5/3:ℝ)) ((tf_kinetic_integrable hf).const_mul (2/3:ℝ)),integral_const_mul,integral_const_mul] at H
  exact H

/-- A lower supporting sequence of the kinetic functional converges
exactly to the limit kinetic energy under weak L5/3 test convergence. -/
theorem tf_kinetic_weak_support {u:ℕ→X→ℝ}{f:X→ℝ}
    (hu:∀ n,TFDensity (u n))(hf:TFDensity f)(hweak:TFWeakTests u f):
    ∃ a:ℕ→ℝ,(∀ n,a n≤∫ x,u n x^((5:ℝ)/3)) ∧ Tendsto a atTop (𝓝 (∫ x,f x^((5:ℝ)/3))):=by
  let a:=fun n:ℕ=>(5/3:ℝ)*(∫ x,u n x*f x^((2:ℝ)/3))-(2/3:ℝ)*(∫ x,f x^((5:ℝ)/3))
  refine ⟨a,fun n=>tf_kinetic_affine_lower hf (hu n),?_⟩
  have H:=hweak (fun x=>f x^((2:ℝ)/3)) (tf_kinetic_power_test hf)
  have E:(fun x:X=>f x*f x^((2:ℝ)/3))=fun x=>f x^((5:ℝ)/3):=by
    funext x
    calc
      _=f x^(1:ℝ)*f x^((2:ℝ)/3):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add_of_nonneg (hf.nonneg x) (by norm_num:(0:ℝ)≤1) (by norm_num:(0:ℝ)≤2/3)];norm_num
  change Tendsto (fun n=>∫ x,u n x*f x^((2:ℝ)/3)) atTop (𝓝 (∫ x,f x*f x^((2:ℝ)/3))) at H
  rw [E] at H
  have HH:=((tendsto_const_nhds (x:=(5/3:ℝ))).mul H).sub_const ((2/3:ℝ)*(∫ x,f x^((5:ℝ)/3)))
  have EQ:(5/3:ℝ)*(∫ x,f x^((5:ℝ)/3))-(2/3:ℝ)*(∫ x,f x^((5:ℝ)/3))=(∫ x,f x^((5:ℝ)/3)):=by ring
  rw [EQ] at HH
  exact HH

end
end ScottKinetic
#print axioms ScottKinetic.tf_kinetic_integrable
#print axioms ScottKinetic.tf_kinetic_power_test
#print axioms ScottKinetic.tf_kinetic_affine_lower
#print axioms ScottKinetic.tf_kinetic_weak_support
