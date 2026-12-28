import ScottPhysicalScottFromGenericWeakSubsequence

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3

theorem sc_rpow_superadd_5_4 (a b:ℝ)(ha:0≤a)(hb:0≤b):
    a^((5:ℝ)/4)+b^((5:ℝ)/4)≤(a+b)^((5:ℝ)/4):=by
  have hab:0≤a+b:=add_nonneg ha hb
  have h1:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha (show a≤a+b by linarith) (by norm_num:0≤(1:ℝ)/4)) ha
  have h2:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (show b≤a+b by linarith) (by norm_num:0≤(1:ℝ)/4)) hb
  rw [show (5:ℝ)/4=1+1/4 by norm_num,Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
    Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num),Real.rpow_add_of_nonneg hab (by norm_num) (by norm_num)]
  simp only [Real.rpow_one]
  nlinarith only [h1,h2]

theorem sc_abs_rpow_5_2_eq_sq (a:ℝ):|a|^((5:ℝ)/2)=(a^2)^((5:ℝ)/4):=by
  rw [show (5:ℝ)/2=2*(5/4) by norm_num,Real.rpow_mul (abs_nonneg a),Real.rpow_two,sq_abs]

/-- Scalar midpoint Clarkson inequality for the exact test exponent q=5/2. -/
theorem sc_scalar_clarkson_midpoint (a b:ℝ):
    |(a+b)/2|^((5:ℝ)/2)+|(a-b)/2|^((5:ℝ)/2)≤
      (|a|^((5:ℝ)/2)+|b|^((5:ℝ)/2))/2:=by
  simp_rw [sc_abs_rpow_5_2_eq_sq]
  have H:=sc_rpow_superadd_5_4 (((a+b)/2)^2) (((a-b)/2)^2) (sq_nonneg _) (sq_nonneg _)
  rw [show ((a+b)/2)^2+((a-b)/2)^2=(a^2+b^2)/2 by ring] at H
  refine H.trans ?_
  have hc:ConvexOn ℝ (Ici (0:ℝ)) (fun x:ℝ=>x^((5:ℝ)/4)):=convexOn_rpow (by norm_num)
  have hc' := hc.2 (show a^2∈Ici (0:ℝ) by exact sq_nonneg a) (show b^2∈Ici (0:ℝ) by exact sq_nonneg b)
    (show 0≤(1:ℝ)/2 by norm_num) (show 0≤(1:ℝ)/2 by norm_num) (by norm_num : (1:ℝ)/2+1/2=1)
  change ((1/2:ℝ)*a^2+(1/2:ℝ)*b^2)^((5:ℝ)/4)≤(1/2:ℝ)*(a^2)^((5:ℝ)/4)+(1/2:ℝ)*(b^2)^((5:ℝ)/4) at hc'
  convert hc' using 1 <;> ring_nf

end
end ScottKinetic
#print axioms ScottKinetic.sc_scalar_clarkson_midpoint
