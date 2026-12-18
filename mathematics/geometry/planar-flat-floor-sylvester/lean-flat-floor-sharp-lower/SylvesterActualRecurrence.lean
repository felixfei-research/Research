import SylvesterLabelLaw

open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle

theorem actual_highest_recurrence (K : NormalBody) (m : ℕ) :
    massSuccess (m+1) K.carrier (0,0) (1,0) =
      (m+1 : ℝ≥0∞) * ∑ b : Fin m → Bool,
      ∫⁻ p : Plane, (if 0 < p.2 then
        massSuccess (leftN b) (leftCap K.carrier (p.1/p.2) p.2) (0,0) p *
        massSuccess (rightN b) (rightCap K.carrier (p.1/p.2) p.2) (1,0) p else 0) ∂(volume.restrict K.carrier) := by
  rw [actual_probability_is_sum, Fintype.sum_prod_type]
  simp_rw [actual_assignment_integral K.compact.isClosed.measurableSet]
  simp [nsmul_eq_mul]

theorem true_iid_eq_massLaw (K : NormalBody) (m : ℕ) :
    iidLaw m K.carrier = massLaw m K.carrier := by
  simp [iidLaw,massLaw,uniformOn,K.normalized]

theorem actual_highest_recurrence_iid (K : NormalBody) (m : ℕ) :
    successProbability (m+1) K.carrier (0,0) (1,0) =
      ((m+1 : ℝ≥0∞) * ∑ b : Fin m → Bool,
      ∫⁻ p : Plane, (if 0 < p.2 then
        massSuccess (leftN b) (leftCap K.carrier (p.1/p.2) p.2) (0,0) p *
        massSuccess (rightN b) (rightCap K.carrier (p.1/p.2) p.2) (1,0) p else 0) ∂(volume.restrict K.carrier)).toReal := by
  unfold successProbability
  rw [true_iid_eq_massLaw]
  exact congrArg ENNReal.toReal (actual_highest_recurrence K m)

end SylvesterTriangle

#print axioms SylvesterTriangle.actual_highest_recurrence_iid
#print axioms SylvesterTriangle.NormalBody.actual_equal_mass_bound
#print axioms SylvesterTriangle.NormalBody.left_cap_area_lower
#print axioms SylvesterTriangle.NormalBody.right_cap_area_lower
