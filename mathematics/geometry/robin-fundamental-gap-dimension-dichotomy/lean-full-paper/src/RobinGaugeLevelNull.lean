import RobinSurfaceCutoff
import Mathlib.Analysis.Convex.Measure

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem centered_gauge_frontier (K : Region dim) {c : Point dim} (hc : c∈K.carrier) (x : Point dim) :
    centeredGauge K c x = 1 ↔ x∈frontier K.carrier := by
  have H := SharpSteklov.steklov_gauge_frontier K.convex.closure
    (by rwa [K.interiorClosure] : c∈interior (closure K.carrier)) (z:=x-c)
  have he : frontier (closure K.carrier) = frontier K.carrier := by
    unfold frontier
    rw [closure_closure,K.interiorClosure,K.open_carrier.interior_eq]
  rw [he] at H
  simpa [centeredGauge,radialGauge,add_sub_cancel_left] using H

theorem centered_gauge_dilation (K : Region dim) (c x : Point dim) {r : ℝ} (hr : 0≤r) :
    centeredGauge K c (dilation c r x) = r*centeredGauge K c x := by
  unfold centeredGauge dilation
  rw [add_sub_cancel_left,radial_gauge_smul K c hr]

theorem centered_gauge_level_null (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {r : ℝ} (hr : 0<r) :
    (volume : Measure (Point dim)) {x | centeredGauge K c x = r} = 0 := by
  have he : {x : Point dim | centeredGauge K c x = r} =
      dilation c r⁻¹ ⁻¹' frontier K.carrier := by
    ext x
    rw [mem_setOf_eq,mem_preimage,←centered_gauge_frontier K hc,
      centered_gauge_dilation K c x (inv_nonneg.mpr hr.le)]
    constructor
    · intro h
      rw [h,inv_mul_cancel₀ hr.ne']
    · intro h
      apply mul_left_cancel₀ (inv_ne_zero hr.ne')
      rw [h,inv_mul_cancel₀ hr.ne']
  rw [he,←Measure.map_apply (dilation_continuous c r⁻¹).measurable isClosed_frontier.measurableSet,
    dilation_volume c (inv_pos.mpr hr),Measure.smul_apply,K.convex.addHaar_frontier volume,smul_zero]

#print axioms centered_gauge_level_null
end RobinFull
