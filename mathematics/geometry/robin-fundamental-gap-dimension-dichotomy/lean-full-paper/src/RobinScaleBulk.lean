import RobinRegionScale
import RobinInwardDilation
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem scale_bulk_measure (K : Region dim) (a : ℝ) (ha : 0<a) :
    Measure.map (fun z : Point dim=>a•z) (BulkMeasure K.carrier) =
      ENNReal.ofReal (a^dim)⁻¹ • BulkMeasure (scaledRegion K a ha).carrier := by
  have hm : Measurable (fun z : Point dim=>a•z) := measurable_const_smul _
  have hpre : (fun z : Point dim=>a•z) ⁻¹' (scaledRegion K a ha).carrier=K.carrier := by
    ext z; constructor
    · rintro ⟨y,hy,hEq⟩
      have H := congrArg (fun w : Point dim=>a⁻¹•w) hEq
      simp only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at H
      rwa [←H]
    · intro hz
      exact smul_mem_smul_set hz
  change Measure.map (fun z : Point dim=>a•z) (volume.restrict K.carrier)=_
  rw [←hpre,←Measure.restrict_map hm (scaledRegion K a ha).open_carrier.measurableSet]
  have H := Measure.map_addHaar_smul (volume : Measure (Point dim)) ha.ne'
  rw [finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (inv_pos.mpr (pow_pos ha _))] at H
  rw [H,Measure.restrict_smul]

theorem scale_bulk_lintegral (K : Region dim) (a : ℝ) (ha : 0<a) (F : Point dim→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F x ∂BulkMeasure (scaledRegion K a ha).carrier) =
      ENNReal.ofReal (a^dim)*∫⁻ x,F (a•x) ∂BulkMeasure K.carrier := by
  rw [←lintegral_map hF (measurable_const_smul a),scale_bulk_measure K a ha,lintegral_smul_measure,smul_eq_mul,
    ←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg ha.le _),
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),ENNReal.ofReal_one,one_mul]

theorem scale_bulk_integral (K : Region dim) (a : ℝ) (ha : 0<a) (F : Point dim→ℝ) (hF : Measurable F) :
    (∫ x,F x ∂BulkMeasure (scaledRegion K a ha).carrier) =
      a^dim*∫ x,F (a•x) ∂BulkMeasure K.carrier := by
  rw [←integral_map (measurable_const_smul a).aemeasurable hF.aestronglyMeasurable,
    scale_bulk_measure K a ha,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le _)),
    smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]

#print axioms scale_bulk_measure
#print axioms scale_bulk_lintegral
#print axioms scale_bulk_integral
end RobinFull
