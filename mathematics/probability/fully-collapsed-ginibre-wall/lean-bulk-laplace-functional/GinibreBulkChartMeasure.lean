import GinibreBulkChartLaplace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory MeasureTheory.Measure Set Real Complex Filter
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkCoordinateEquiv (n : ℕ) (y₀ a : ℝ) : (ℝ × ℝ) ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans
    (((Homeomorph.smul ((isUnit_iff_ne_zero.mpr (inv_ne_zero (bulkN_pos n).ne')).unit) : ℂ ≃ₜ ℂ).toMeasurableEquiv).trans
      (MeasurableEquiv.addRight ((a:ℂ)+(y₀:ℂ)*Complex.I)))

@[simp] lemma bulkCoordinateEquiv_apply (n : ℕ) (y₀ a : ℝ) (x : ℝ × ℝ) :
    bulkCoordinateEquiv n y₀ a x = bulkPhysicalPoint n y₀ a x := by
  unfold bulkCoordinateEquiv bulkPhysicalPoint bulkChart
  simp only [MeasurableEquiv.trans_apply]
  have hx : Complex.measurableEquivRealProd.symm x = ((x.1:ℂ)+(x.2:ℂ)*Complex.I) :=
    Complex.equivRealProd_symm_apply x
  rw [hx]
  change (bulkN n)⁻¹ • ((x.1:ℂ)+(x.2:ℂ)*Complex.I) + ((a:ℂ)+(y₀:ℂ)*Complex.I) = _
  push_cast
  rw [Complex.real_smul]
  push_cast
  ring

lemma bulkCoordinateEquiv_map_volume (n : ℕ) (y₀ a : ℝ) :
    Measure.map (bulkCoordinateEquiv n y₀ a) volume =
      ENNReal.ofReal ((bulkN n)^2) • (volume : Measure ℂ) := by
  unfold bulkCoordinateEquiv
  let T := MeasurableEquiv.addRight ((a:ℂ)+(y₀:ℂ)*Complex.I)
  let S : ℂ ≃ᵐ ℂ :=
    (Homeomorph.smul ((isUnit_iff_ne_zero.mpr (inv_ne_zero (bulkN_pos n).ne')).unit) : ℂ ≃ₜ ℂ).toMeasurableEquiv
  change Measure.map (Complex.measurableEquivRealProd.symm.trans (S.trans T)) volume = _
  rw [MeasurableEquiv.coe_trans,← Measure.map_map (S.trans T).measurable
    Complex.measurableEquivRealProd.symm.measurable,Complex.volume_preserving_equiv_real_prod.symm.map_eq]
  rw [MeasurableEquiv.coe_trans,← Measure.map_map T.measurable S.measurable]
  change Measure.map T (Measure.map ((bulkN n)⁻¹ • ·) (volume : Measure ℂ)) = _
  rw [map_addHaar_smul _ (inv_ne_zero (bulkN_pos n).ne'),Complex.finrank_real_complex,
    inv_pow,inv_inv,abs_of_nonneg (sq_nonneg _),Measure.map_smul]
  change _ • Measure.map (fun z : ℂ => z+((a:ℂ)+(y₀:ℂ)*Complex.I)) volume = _
  rw [map_add_right_eq_self]

lemma bulk_wall_boundary_null (a : ℝ) : ∀ᵐ z ∂(volume : Measure ℂ), z.re ≠ a := by
  have ha : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    simp [ae_iff]
  have hp : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ a := by
    change ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.1 ≠ a
    exact quasiMeasurePreserving_fst.ae ha
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

theorem bulk_actual_wall_chart_measure (n : ℕ) (y₀ a : ℝ) :
    Measure.map (bulkCoordinateEquiv n y₀ a) bulkHalfPlane =
      ENNReal.ofReal ((bulkN n)^2) • (volume.restrict (wall a)) := by
  let S : Set ℂ := {z | a < z.re}
  let E := bulkCoordinateEquiv n y₀ a
  have hpre : E ⁻¹' S = Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := by
    ext q
    change a < (E q).re ↔ 0 < q.1 ∧ q.2 ∈ (univ : Set ℝ)
    rw [show E q = _ from bulkCoordinateEquiv_apply n y₀ a q]
    unfold bulkPhysicalPoint
    simp [div_pos_iff_of_pos_right (bulkN_pos n)]
  have hrestrict : bulkHalfPlane = (volume : Measure (ℝ × ℝ)).restrict (E ⁻¹' S) := by
    rw [hpre]
    unfold bulkHalfPlane
    change _ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0:ℝ) ×ˢ (univ : Set ℝ))
    rw [← Measure.prod_restrict,restrict_univ]
  have hS : S =ᵐ[(volume : Measure ℂ)] wall a := by
    filter_upwards [bulk_wall_boundary_null a] with z hz
    change (a < z.re) = (a ≤ z.re)
    exact propext ⟨le_of_lt,fun h => lt_of_le_of_ne h (Ne.symm hz)⟩
  change Measure.map E bulkHalfPlane = _
  rw [hrestrict,← E.restrict_map,bulkCoordinateEquiv_map_volume,Measure.restrict_smul,
    Measure.restrict_congr_set hS]

def bulkWallProductMeasure (n : ℕ) (a : ℝ) : Measure (Fin (n+1) → ℂ) :=
  Measure.pi (fun _ => volume.restrict (wall a))

def bulkProductCoordinateEquiv (n : ℕ) (y₀ a : ℝ) : (Fin (n+1) → ℝ × ℝ) ≃ᵐ (Fin (n+1) → ℂ) :=
  MeasurableEquiv.piCongrRight (fun _ => bulkCoordinateEquiv n y₀ a)

theorem bulk_actual_wall_product_chart_measure (n : ℕ) (y₀ a : ℝ) :
    Measure.map (bulkProductCoordinateEquiv n y₀ a) (bulkPhysicalMu (n+1)) =
      (ENNReal.ofReal ((bulkN n)^2))^(n+1) • bulkWallProductMeasure n a := by
  let E := bulkCoordinateEquiv n y₀ a
  let c := ENNReal.ofReal ((bulkN n)^2)
  let ν : Measure ℂ := volume.restrict (wall a)
  have hsingle : Measure.map E bulkHalfPlane = c • ν := bulk_actual_wall_chart_measure n y₀ a
  letI : SigmaFinite (c • ν) := by
    change SigmaFinite (Real.toNNReal ((bulkN n)^2) • ν)
    infer_instance
  letI : SigmaFinite (Measure.map E bulkHalfPlane) := by rw [hsingle]; infer_instance
  change Measure.map (fun (x : Fin (n+1) → ℝ × ℝ) i => E (x i)) (Measure.pi (fun _ => bulkHalfPlane)) =
    c^(n+1) • Measure.pi (fun _ : Fin (n+1) => ν)
  rw [Measure.pi_map_pi (fun _ => E.measurable.aemeasurable)]
  simp_rw [hsingle]
  refine Measure.pi_eq (μ := fun _ : Fin (n+1) => c • ν) (fun s hs => ?_)
  rw [Measure.smul_apply,Measure.pi_pi]
  change c ^ (n+1) * (∏ i, ν (s i)) = ∏ i, c * ν (s i)
  rw [Finset.prod_mul_distrib]
  simp

#print axioms bulk_actual_wall_product_chart_measure
end
end GinibreWall
