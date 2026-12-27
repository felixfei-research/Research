import ScottPhysicalScottWithHydrogen

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Metric Filter
open scoped ENNReal Topology
local notation "X" => Space 3
set_option maxHeartbeats 950000

/-- Actual affine physical cell is carried onto the prescribed
physical radius, with the exact three-dimensional Jacobian. -/
theorem physical_cell_preimage {a:ℝ}(ha:0<a)(p:X)(r:ℝ):
    (fun x:X=>p+a • x) ⁻¹' ball p (a*r)=ball (0:X) r:=by
  ext x
  change dist (p+a • x) p<a*r ↔ dist x 0<r
  rw [dist_eq_norm,show p+a • x-p=a • x by abel,norm_smul,Real.norm_of_nonneg ha.le,dist_zero_right]
  exact mul_lt_mul_left ha

theorem physical_cell_map_measure {a:ℝ}(ha:0<a)(p:X)(r:ℝ):
    Measure.map (fun x:X=>p+a • x) ((volume:Measure X).restrict (ball 0 r))=
      ENNReal.ofReal ((a^3)⁻¹) • (volume.restrict (ball p (a*r))) :=by
  have hMeas:Measurable (fun x:X=>p+a • x):=measurable_const.add (measurable_const.smul measurable_id)
  have hm:Measure.map (fun x:X=>p+a • x) (volume:Measure X)=ENNReal.ofReal ((a^3)⁻¹) • volume:=by
    have he:affineCoordinate a (physicalScaleCenter a p)=(fun x:X=>p+a • x):=
      funext (fun x=>physical_scale_coordinate ha p x)
    rw [←he,affine_coordinate_measure ha]
  have hr:=Measure.restrict_map (μ:=(volume:Measure X)) hMeas (measurableSet_ball (x:=p) (ε:=a*r))
  rw [physical_cell_preimage ha p r,hm,Measure.restrict_smul] at hr
  exact hr.symm

/-- Change of variables for actual local physical test integrals. -/
theorem physical_cell_integral_change {a:ℝ}(ha:0<a)(p:X)(r:ℝ)(f:X→ℝ)(hf:Measurable f):
    (∫ x in ball (0:X) r,a^3*f (p+a • x))=∫ x in ball p (a*r),f x:=by
  have hm:=physical_cell_map_measure ha p r
  have hMeas:Measurable (fun x:X=>p+a • x):=measurable_const.add (measurable_const.smul measurable_id)
  have he: (∫ x in ball (0:X) r,f (p+a • x))=
      ((a^3)⁻¹)*(∫ x in ball p (a*r),f x):=by
    rw [←integral_map_of_stronglyMeasurable hMeas hf.stronglyMeasurable,hm,integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity :0≤((a^3)⁻¹)),smul_eq_mul]
  rw [integral_const_mul,he,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

theorem physical_cell_scaled_integrable {a:ℝ}(ha:0<a)(p:X)(r:ℝ)(f:X→ℝ)(hf:Measurable f)
    (hI:IntegrableOn f (ball p (a*r))):
    IntegrableOn (fun x=>a^3*f (p+a • x)) (ball (0:X) r):=by
  have hm:=physical_cell_map_measure ha p r
  have hMeas:Measurable (fun x:X=>p+a • x):=measurable_const.add (measurable_const.smul measurable_id)
  have hMap:Integrable f (Measure.map (fun x:X=>p+a • x) ((volume:Measure X).restrict (ball 0 r))):=by
    rw [hm]
    exact hI.smul_measure ENNReal.ofReal_ne_top
  exact ((integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable hMeas.aemeasurable).1 hMap).const_mul _


end
end ScottKinetic
#print axioms ScottKinetic.physical_cell_map_measure
#print axioms ScottKinetic.physical_cell_integral_change
#print axioms ScottKinetic.physical_cell_scaled_integrable
