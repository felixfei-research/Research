import GinibreBulkChartMeasure

open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkOfficialConditionedLaPlace (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
  (∫ z : Fin (n+1) → ℂ,
    (∏ i, (1+h ((bulkCoordinateEquiv n y₀ a).symm (z i)))) *
      ((dens (bulkN n) z : ℝ):ℂ) ∂bulkWallProductMeasure n a) /
    (∫ z : Fin (n+1) → ℂ, ((dens (bulkN n) z : ℝ):ℂ) ∂bulkWallProductMeasure n a)

theorem bulk_actual_conditioned_chart_identity (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) :
    bulkConditionalChartLaplace n y₀ a h = bulkOfficialConditionedLaPlace n y₀ a h := by
  let E := bulkProductCoordinateEquiv n y₀ a
  let c := (ENNReal.ofReal ((bulkN n)^2))^(n+1)
  let f := fun (z : Fin (n+1) → ℂ) =>
    (∏ i,(1+h ((bulkCoordinateEquiv n y₀ a).symm (z i)))) *
      ((dens (bulkN n) z : ℝ):ℂ)
  let g := fun (z : Fin (n+1) → ℂ) => ((dens (bulkN n) z : ℝ):ℂ)
  have hmap : Measure.map E (bulkPhysicalMu (n+1)) =
      c • bulkWallProductMeasure n a := bulk_actual_wall_product_chart_measure n y₀ a
  have hInt (f : (Fin (n+1) → ℂ) → ℂ) :
      (∫ x, f (E x) ∂bulkPhysicalMu (n+1)) =
        c.toReal • (∫ z,f z ∂bulkWallProductMeasure n a) := by
    rw [← integral_map_equiv E, hmap, integral_smul_measure]
  have hE (x : Fin (n+1) → ℝ × ℝ) (i : Fin (n+1)) :
      E x i = bulkPhysicalPoint n y₀ a (x i) :=
    bulkCoordinateEquiv_apply _ _ _ _
  have hf (x : Fin (n+1) → ℝ × ℝ) :
      (∏ i,(1+h (x i))) * ((dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)):ℝ):ℂ) =
      f (E x) := by
    unfold f
    have he : (fun i => bulkPhysicalPoint n y₀ a (x i)) = E x := (funext (hE x)).symm
    rw [he]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (1+h (x i)) = 1+h ((bulkCoordinateEquiv n y₀ a).symm (bulkCoordinateEquiv n y₀ a (x i)))
    rw [MeasurableEquiv.symm_apply_apply]
  have hg (x : Fin (n+1) → ℝ × ℝ) :
      ((dens (bulkN n) (fun i => bulkPhysicalPoint n y₀ a (x i)):ℝ):ℂ) = g (E x) := by
    unfold g
    congr 2
    exact (funext (hE x)).symm
  unfold bulkConditionalChartLaplace
  simp_rw [hf,hg]
  rw [hInt,hInt,Complex.real_smul,Complex.real_smul]
  have hc : (c.toReal:ℂ) ≠ 0 := by
    unfold c
    rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (sq_nonneg _)]
    have hn : 0 < ((bulkN n)^2)^(n+1) := by have hn := bulkN_pos n; positivity
    exact Complex.ofReal_ne_zero.mpr hn.ne'
  rw [mul_div_mul_left _ _ hc]
  rfl

theorem bulk_actual_conditioned_ginibre_compact_Laplace (y₀ a L : ℝ) (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L) (hsupp : ∀ x ∉ S, h x = 0) :
    Tendsto (fun n => bulkOfficialConditionedLaPlace n y₀ a h) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) h
        (fun x y => bulkPrintedKernel y₀ a x.1 x.2 y.1 y.2))) := by
  simp_rw [← bulk_actual_conditioned_chart_identity]
  exact bulk_actual_conditioned_chart_Laplace_limit y₀ a L ha hy h hm hb S hS hfin hcoord hsupp

#print axioms bulk_actual_conditioned_ginibre_compact_Laplace
end
end GinibreWall
