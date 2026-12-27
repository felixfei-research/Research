import ScottTFKineticEnergyBudget

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 700000

def tfScreenBudgetConst (k:ℝ):ℝ:=tfKineticBudgetConst k*tfNearConst+1

theorem tf_screen_budget_const_pos {k:ℝ}(hk:0<k):0<tfScreenBudgetConst k:=by
  unfold tfScreenBudgetConst tfKineticBudgetConst tfNearConst
  have h:=unitVolume_pos
  have H:0≤max 1 (((((6*unitVolume)^((2:ℝ)/5))+1)/k)^((3:ℝ)/2)):=zero_le_one.trans (le_max_left _ _)
  have hP:0≤(6*unitVolume)^((2:ℝ)/5):=Real.rpow_nonneg (mul_nonneg (by norm_num) h.le) _
  positivity

/-- Actual global screened Coulomb estimate from the physical TF
mass and nonpositive variational energy, without an assumed
kinetic norm or a pre-assumed screening bound. -/
theorem tf_screen_from_energy {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)
    (tf:X→ℝ)(hn:∀ y,0≤tf y)(hm:Measurable tf)(hI:Integrable tf)
    (hLp:MemLp tf (ENNReal.ofReal (5/3:ℝ)) volume)
    {Z k:ℝ}(hZ:0<Z)(hk:0<k)(ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (hMass:(∫ y,tf y)≤Z)
    (hEnergy:k*(∫ y,tf y^((5:ℝ)/3))+tfHartreeEnergy tf-
      (∑ j,α j*Z*tfScreen tf (R j))≤0):
    ∀ x,|tfScreen tf x|≤tfScreenBudgetConst k*Z^((4:ℝ)/3):=by
  exact tf_screen_from_kinetic_mass tf hn hm hI hLp hZ
    (show 0≤tfKineticBudgetConst k by unfold tfKineticBudgetConst;exact zero_le_one.trans (le_max_left _ _))
    hMass (tf_kinetic_from_energy R α tf hn hm hI hLp hZ hk ha hTot hMass hEnergy)

end
end ScottKinetic
#print axioms ScottKinetic.tf_screen_budget_const_pos
#print axioms ScottKinetic.tf_screen_from_energy
