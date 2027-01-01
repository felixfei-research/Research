import RobinAnisotropicPlane
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem anisotropic_axis_map (c a : ℝ) (ha : 0<a) :
    Measure.map (fun t : ℝ=>c+a*t) volume=ENNReal.ofReal a⁻¹ • volume := by
  have h1 : Measurable (fun t : ℝ=>c+t):=measurable_const.add measurable_id
  have h2 : Measurable (fun t : ℝ=>a*t):=measurable_const.mul measurable_id
  rw [show (fun t : ℝ=>c+a*t)=(fun t=>c+t)∘(fun t=>a*t) from rfl,←Measure.map_map h1 h2,
    Real.map_volume_mul_left ha.ne',abs_of_nonneg (inv_pos.mpr ha).le,Measure.map_smul]
  rw [(measurePreserving_add_left (volume:Measure ℝ) c).map_eq]
theorem anisotropic_pull_volume (c L e : ℝ) (hL : 0<L) (he : 0<e) :
    Measure.map (anisotropicPull c L e) volume=ENNReal.ofReal (L*e)⁻¹ • volume := by
  let F:ℝ×ℝ→ℝ×ℝ:=Prod.map (fun t=>c+L*t) (fun t=>e*t)
  have hF : Measurable F:= (measurable_const.add (measurable_const.mul measurable_id)).prodMap (measurable_const.mul measurable_id)
  have hE : anisotropicPull c L e=euclideanCoordinates.symm ∘ F ∘ euclideanCoordinates := rfl
  rw [hE,←Function.comp_assoc,←Measure.map_map (euclideanCoordinates.symm.measurable.comp hF) euclideanCoordinates.measurable,
    euclideanCoordinates_volumePreserving.map_eq]
  rw [←Measure.map_map euclideanCoordinates.symm.measurable hF]
  change Measure.map euclideanCoordinates.symm (Measure.map F ((volume:Measure ℝ).prod volume))=_
  unfold F
  have hmL : Measurable (fun t : ℝ=>c+L*t):=measurable_const.add (measurable_const.mul measurable_id)
  have hme : Measurable (fun t : ℝ=>e*t):=measurable_const.mul measurable_id
  rw [←Measure.map_prod_map (volume:Measure ℝ) (volume:Measure ℝ) hmL hme,
    anisotropic_axis_map c L hL,Real.map_volume_mul_left he.ne',abs_of_nonneg (inv_pos.mpr he).le,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    Measure.map_smul]
  change (ENNReal.ofReal L⁻¹*ENNReal.ofReal e⁻¹) • Measure.map euclideanCoordinates.symm (volume:Measure (ℝ×ℝ))=_
  rw [(euclideanCoordinates_volumePreserving.symm euclideanCoordinates).map_eq]
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),mul_inv_rev, mul_comm e⁻¹ L⁻¹]
#print axioms anisotropic_axis_map
#print axioms anisotropic_pull_volume
end RobinFull
