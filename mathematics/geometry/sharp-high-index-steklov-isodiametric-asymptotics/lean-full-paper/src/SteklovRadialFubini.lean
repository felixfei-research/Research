import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace SharpSteklov

/-- Exact Jacobian for the one-dimensional transverse map t↦r t. -/
theorem steklov_radial_fubini_slice (g : ℝ→ℝ≥0∞) (hg : Measurable g)
    {r : ℝ} (hr : 0<r) :
    (∫⁻ t : ℝ, ENNReal.ofReal r*g (r*t))=∫⁻ y : ℝ,g y := by
  have hcomp : Measurable (fun t : ℝ=>g (r*t)) := hg.comp (measurable_const.mul measurable_id)
  rw [lintegral_const_mul _ hcomp]
  have hmap := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  have hmul : Measurable (fun t : ℝ=>r*t) := measurable_const.mul measurable_id
  rw [←lintegral_map hg hmul]
  change ENNReal.ofReal r * ∫⁻ y, g y ∂Measure.map (r • ·) volume = _
  rw [hmap,Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),lintegral_smul_measure]
  change ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * ∫⁻ y, g y) = _
  rw [←mul_assoc,←ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul]

/-- The genuine Cartesian (r,y) integration on the positive halfplane.
The r factor is the physical Jacobian, not an abstract chart measure. -/
theorem steklov_radial_fubini (g : ℝ×ℝ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t : ℝ, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*g (r,r*t)) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ y : ℝ, g (r,y) := by
  let F : ℝ×ℝ→ℝ≥0∞ := fun p=>ENNReal.ofReal p.2*g (p.2,p.2*p.1)
  have hF : Measurable F := by
    exact (ENNReal.measurable_ofReal.comp measurable_snd).mul
      (hg.comp (measurable_snd.prodMk (measurable_snd.mul measurable_fst)))
  rw [show (∫⁻ t : ℝ, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*g (r,r*t)) =
    (∫⁻ t : ℝ, ∫⁻ r, F (t,r) ∂volume.restrict (Ioi (0:ℝ))) from rfl]
  rw [lintegral_lintegral (μ:=volume) (ν:=volume.restrict (Ioi (0:ℝ))) (f:=fun t r=>F (t,r)) hF.aemeasurable]
  rw [lintegral_prod_symm _ hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
  exact steklov_radial_fubini_slice (fun y=>g (r,y)) (hg.comp (measurable_const.prodMk measurable_id)) hr

#print axioms steklov_radial_fubini_slice
#print axioms steklov_radial_fubini
end SharpSteklov
