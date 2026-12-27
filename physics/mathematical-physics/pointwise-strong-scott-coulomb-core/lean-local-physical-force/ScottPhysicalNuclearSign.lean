import ScottActualBochnerPointwise
import ScottUncutGraphForce

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {M:ℕ}

theorem scaled_nuclear_scalar_eq (R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(x:Space 3):
    a*remoteNuclear R Z x = -ScottFourier.tagNuclearPotential (fun j=>a*Z j) R x:=by
  unfold remoteNuclear ScottFourier.tagNuclearPotential ScottFourier.tagHardyWeight ScottFourier.coulombR
  simp only [zero_pow (by norm_num:2≠0),zero_add,Real.sqrt_sq (norm_nonneg _)]
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {X H:Type*}[MeasurableSpace X]{μ:Measure X}
    [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 μ

/-- The literal negative nuclear potential in the actual four-field
Bochner equation yields the positive right-hand-side convention used
in all local Caccioppoli estimates. -/
theorem four_field_positive_rhs_ae (T A V W U:L)(f:X→ℝ)
    (he:T+A+V+W=0)(hV:∀ᵐ x ∂μ,V x=(-f x) • U x):
    ∀ᵐ x ∂μ,T x+A x+W x=f x • U x:=by
  filter_upwards [four_field_equation_ae T A V W he,hV] with x he hv
  rw [hv,neg_smul] at he
  calc
    _=(T x+A x+(-(f x • U x))+W x)+f x • U x:=by abel
    _=_:=by rw [he,zero_add]

end
end ScottKinetic
#print axioms ScottKinetic.scaled_nuclear_scalar_eq
#print axioms ScottKinetic.four_field_positive_rhs_ae
