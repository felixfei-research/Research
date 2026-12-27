import ScottTFChemicalBound

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 800000

def tfScreenChemicalConst (M:ℕ)(χ k:ℝ):ℝ:=max (tfScreenBudgetConst k) (tfChemicalNegativeConst M χ)

/-- Both the chemical potential and the actual global screening
estimate are now consequences of the TF Euler equation, integrable
density, comparable total mass and nonpositive physical energy.
No chemical-potential, screening or kinetic estimate is assumed. -/
theorem tf_screen_chemical_from_energy {M:ℕ}(hM:0<M)
    (R:Fin M→X)(α:Fin M→ℝ)(tf:X→ℝ)(ν:ℝ)
    (hn:∀ y,0≤tf y)(hm:Measurable tf)(hI:Integrable tf)
    (hLp:MemLp tf (ENNReal.ofReal (5/3:ℝ)) volume)
    {Z k χ:ℝ}(hZ:0<Z)(hk:0<k)(hχ:0<χ)
    (ha:∀ j,0≤α j)(hTot:(∑ j,α j)≤1)
    (hMassLo:χ*Z≤∫ y,tf y)(hMass:(∫ y,tf y)≤Z)
    (hEnergy:k*(∫ y,tf y^((5:ℝ)/3))+tfHartreeEnergy tf-
      (∑ j,α j*Z*tfScreen tf (R j))≤0)
    (hEuler:∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf ν y)):
    0 < tfScreenChemicalConst M χ k ∧
      (∀ x,|tfScreen tf x|≤tfScreenChemicalConst M χ k*Z^((4:ℝ)/3)) ∧
      |ν|≤tfScreenChemicalConst M χ k*Z^((4:ℝ)/3):=by
  let C:=tfScreenChemicalConst M χ k
  have hC:0<C:=(tf_screen_budget_const_pos hk).trans_le (le_max_left _ _)
  have hP:0≤Z^((4:ℝ)/3):=Real.rpow_nonneg hZ.le _
  have hS:=tf_screen_from_energy R α tf hn hm hI hLp hZ hk ha hTot hMass hEnergy
  have hSC:∀ x,|tfScreen tf x|≤C*Z^((4:ℝ)/3):=fun x=>(hS x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
  refine ⟨hC,hSC,?_⟩
  by_cases H:0≤ν
  · rw [abs_of_nonneg H]
    exact tf_chemical_upper R α tf hZ ha hI hSC hEuler
  · have hν:0< -ν:=neg_pos.mpr (lt_of_not_ge H)
    have hEuler':∀ y,tf y=tfWeylDensity (tfEffectivePotential R α Z tf (-(-ν)) y):=by simpa using hEuler
    have hL:=tf_chemical_negative_bound hM R α tf hZ hν hχ ha hTot hn hI hMassLo hEuler'
    rw [abs_of_nonpos (le_of_not_ge H)]
    exact hL.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP)
end
end ScottKinetic
#print axioms ScottKinetic.tf_screen_chemical_from_energy
