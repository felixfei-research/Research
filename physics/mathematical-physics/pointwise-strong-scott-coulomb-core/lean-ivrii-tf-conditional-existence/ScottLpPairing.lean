import ScottLpCountableDenseTests

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩
local instance : ENNReal.HolderConjugate (ENNReal.ofReal (5/3:ℝ)) (ENNReal.ofReal (5/2:ℝ)):=
  ((Real.holderConjugate_iff.mpr (by norm_num)):(5/3:ℝ).HolderConjugate (5/2:ℝ)).ennrealOfReal

def scPrimalNorm (f:X→ℝ):ℝ:=(∫ x:X,‖f x‖^((5:ℝ)/3))^((3:ℝ)/5)

theorem sc_primal_norm_nonnegative (f:X→ℝ):0≤scPrimalNorm f:=
  Real.rpow_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) _

theorem sc_dualLp_norm_from_integral (v:ScottDualLp):
    (∫ x:X,‖v x‖^((5:ℝ)/2))^((2:ℝ)/5)=‖v‖:=by
  rw [←sc_dualLp_norm_power,←Real.rpow_mul (norm_nonneg _)]
  rw [show (5:ℝ)/2*(2/5)=1 by norm_num,Real.rpow_one]

/-- Actual signed Hölder pairing bound on the native Lp quotient. -/
theorem sc_pairing_bound {f:X→ℝ}(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume)(v:ScottDualLp):
    ‖∫ x:X,f x*v x‖≤scPrimalNorm f*‖v‖:=by
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg ((Real.holderConjugate_iff.mpr (by norm_num)):(5/3:ℝ).HolderConjugate (5/2:ℝ))
    (Filter.Eventually.of_forall (fun x:X=>norm_nonneg (f x))) (Filter.Eventually.of_forall (fun x:X=>norm_nonneg (v x)))
    hf.norm (Lp.memLp v).norm
  simp only [show 1/((5:ℝ)/3)=3/5 by norm_num,show 1/((5:ℝ)/2)=2/5 by norm_num] at H
  calc
    _≤∫ x:X,‖f x*v x‖:=norm_integral_le_integral_norm _
    _=∫ x:X,‖f x‖*‖v x‖:=by simp only [norm_mul]
    _≤_:=by rw [←sc_dualLp_norm_from_integral v];exact H

def scPairingLinear (f:X→ℝ)(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume):ScottDualLp→ₗ[ℝ]ℝ where
  toFun v:=∫ x:X,f x*v x
  map_add' u v:=by
    have E:(fun x:X=>f x*(u+v) x)=ᵐ[volume](fun x=>f x*u x+f x*v x):=by
      filter_upwards [Lp.coeFn_add u v] with x hx
      rw [hx]
      simp only [Pi.add_apply]
      ring
    rw [integral_congr_ae E]
    exact integral_add (show Integrable (fun x:X=>f x*u x) volume from hf.integrable_mul (Lp.memLp u)) (show Integrable (fun x:X=>f x*v x) volume from hf.integrable_mul (Lp.memLp v))
  map_smul' c u:=by
    have E:(fun x:X=>f x*(c • u) x)=ᵐ[volume](fun x=>c*(f x*u x)):=by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      rw [hx]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [integral_congr_ae E,integral_const_mul]
    rfl

def scPairingFunctional (f:X→ℝ)(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume):ScottDualFunctional:=
  (scPairingLinear f hf).mkContinuous (scPrimalNorm f) (sc_pairing_bound hf)

theorem sc_pairing_functional_apply (f:X→ℝ)(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume)(v:ScottDualLp):
    scPairingFunctional f hf v=∫ x:X,f x*v x:=rfl

theorem sc_pairing_functional_norm (f:X→ℝ)(hf:MemLp f (ENNReal.ofReal (5/3:ℝ)) volume):
    ‖scPairingFunctional f hf‖≤scPrimalNorm f:=
  (scPairingLinear f hf).mkContinuous_norm_le (sc_primal_norm_nonnegative f) (sc_pairing_bound hf)

end
end ScottKinetic
#print axioms ScottKinetic.sc_pairing_bound
#print axioms ScottKinetic.sc_pairing_functional_norm
