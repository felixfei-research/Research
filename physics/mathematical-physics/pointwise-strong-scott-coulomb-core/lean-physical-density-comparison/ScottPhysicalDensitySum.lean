import ScottPhysicalDensityMass

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
set_option maxHeartbeats 400000

theorem physical_holder_finite_sum {ι:Type*}[Fintype ι]
    (d:ι→X→ℝ)(m:ι→ℝ){K a:ℝ}(ha:0≤a)
    (h:∀ t,(0≤d t 0 ∧ d t 0≤K*m t) ∧
      ∀ y∈ball (0:X) 1,|d t y-d t 0|≤K*m t*Real.sqrt (dist y 0)):
    (0≤a*∑ t,d t 0 ∧ a*(∑ t,d t 0)≤K*(a*∑ t,m t)) ∧
      ∀ y∈ball (0:X) 1,|a*(∑ t,d t y)-a*(∑ t,d t 0)|≤K*(a*∑ t,m t)*Real.sqrt (dist y 0):=by
  constructor
  · refine ⟨mul_nonneg ha (Finset.sum_nonneg (fun t _=>(h t).1.1)),?_⟩
    calc
      _≤a*∑ t:ι,K*m t:=mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun t _=>(h t).1.2)) ha
      _=_:=by rw [←Finset.mul_sum];ring
  · intro y hy
    rw [←mul_sub,abs_mul,abs_of_nonneg (ha),←Finset.sum_sub_distrib]
    calc
      _≤a*∑ t:ι,|d t y-d t 0|:=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha
      _≤a*∑ t:ι,K*m t*Real.sqrt (dist y 0):=mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun t _=>(h t).2 y hy)) ha
      _=_:=by rw [←Finset.sum_mul,←Finset.mul_sum];ring



end
end ScottKinetic
#print axioms ScottKinetic.physical_holder_finite_sum
