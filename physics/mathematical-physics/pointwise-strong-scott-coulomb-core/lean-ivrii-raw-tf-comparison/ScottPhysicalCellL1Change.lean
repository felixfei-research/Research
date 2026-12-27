import ScottPhysicalCellChange

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 700000

/-- Exact pointwise scaled absolute error. -/
theorem physical_scaled_density_error_eq {a:ℝ}(ha:0<a)(p:X)(d e:X→ℝ):
    (fun x=>|scaledDensity d p a x-scaledDensity e p a x|)=
      fun x=>a^3*|d (p+a • x)-e (p+a • x)|:=by
  funext x
  unfold scaledDensity
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤a^3)]

theorem physical_scaled_density_error {a:ℝ}(ha:0<a)(p:X)(r:ℝ)(d e:X→ℝ)
    (hd:Measurable d)(he:Measurable e)
    (hI:IntegrableOn (fun x=>|d x-e x|) (ball p (a*r))):
    IntegrableOn (fun x=>|scaledDensity d p a x-scaledDensity e p a x|) (ball (0:X) r) ∧
    (∫ x in ball (0:X) r,|scaledDensity d p a x-scaledDensity e p a x|)=
      ∫ x in ball p (a*r),|d x-e x|:=by
  let f:X→ℝ:=fun x=>|d x-e x|
  have hf:Measurable f:=continuous_abs.measurable.comp (hd.sub he)
  have H:=physical_scaled_density_error_eq ha p d e
  have hA:=physical_cell_scaled_integrable ha p r f hf hI
  have hB:=physical_cell_integral_change ha p r f hf
  refine ⟨?_,?_⟩
  · rw [H]
    exact hA
  · rw [H]
    exact hB

end
end ScottKinetic
#print axioms ScottKinetic.physical_scaled_density_error_eq
#print axioms ScottKinetic.physical_scaled_density_error
