import GinibreBulkGinibreLawLimit

open MeasureTheory Filter Set Real Complex
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

theorem bulk_actual_physical_coordinates (n : ℕ) (y₀ a : ℝ) (z : ℂ) :
    (bulkCoordinateEquiv n y₀ a).symm z =
      (bulkN n*(z.re-a),bulkN n*(z.im-y₀)) := by
  let x := (bulkCoordinateEquiv n y₀ a).symm z
  have hE : bulkCoordinateEquiv n y₀ a x = z := MeasurableEquiv.apply_symm_apply _ _
  rw [bulkCoordinateEquiv_apply] at hE
  have hr := congrArg Complex.re hE
  have hi := congrArg Complex.im hE
  unfold bulkPhysicalPoint bulkChart at hr hi
  simp only [Complex.add_re,Complex.add_im, Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,zero_sub,sub_zero,add_zero] at hr hi
  change x = _
  apply Prod.ext
  · change x.1 = bulkN n * (z.re-a)
    rw [← hr]
    field_simp [(bulkN_pos n).ne']
    <;> ring
  · change x.2 = bulkN n * (z.im-y₀)
    rw [← hi]
    field_simp [(bulkN_pos n).ne']
    <;> ring

def bulkPhysicalLaplaceWeight (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  ((Real.exp (-f x)-1:ℝ):ℂ)

def bulkActualMicroscopicLaplace (n : ℕ) (y₀ a : ℝ) (f : ℝ × ℝ → ℝ) : ℂ :=
  (∫ z : Fin (n+1) → ℂ,
    (Real.exp (-∑ i, f (bulkN n*((z i).re-a),bulkN n*((z i).im-y₀))):ℂ) *
      ((dens (bulkN n) z : ℝ):ℂ) ∂bulkWallProductMeasure n a) /
    (∫ z : Fin (n+1) → ℂ, ((dens (bulkN n) z : ℝ):ℂ) ∂bulkWallProductMeasure n a)

/-- Compact Laplace-functional convergence on the physical microscopic half-plane. -/
theorem bulk_actual_ginibre_microscopic_Laplace (y₀ a L : ℝ) (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2)
    (f : ℝ × ℝ → ℝ) (hm : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L) (hsupp : ∀ x ∉ S, f x = 0) :
    Tendsto (fun n => bulkActualMicroscopicLaplace n y₀ a f) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) (bulkPhysicalLaplaceWeight f)
        (fun x y => bulkPrintedKernel y₀ a x.1 x.2 y.1 y.2))) := by
  have hme : Measurable (bulkPhysicalLaplaceWeight f) := by unfold bulkPhysicalLaplaceWeight; fun_prop
  have hnorm (x : ℝ × ℝ) : ‖bulkPhysicalLaplaceWeight f x‖ ≤ 1 := by
    unfold bulkPhysicalLaplaceWeight
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (hpos x))))]
    linarith [Real.exp_pos (-f x)]
  have hs (x : ℝ × ℝ) (hx : x ∉ S) : bulkPhysicalLaplaceWeight f x = 0 := by
    simp [bulkPhysicalLaplaceWeight,hsupp x hx]
  have h := bulk_actual_conditioned_ginibre_compact_Laplace y₀ a L ha hy _ hme hnorm S hS hfin hcoord hs
  have he (n : ℕ) : bulkOfficialConditionedLaPlace n y₀ a (bulkPhysicalLaplaceWeight f) =
      bulkActualMicroscopicLaplace n y₀ a f := by
    unfold bulkOfficialConditionedLaPlace bulkActualMicroscopicLaplace
    simp_rw [bulk_actual_physical_coordinates]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    simp only [bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,← add_sub_assoc,add_sub_cancel_left]
    rw [← Complex.ofReal_prod,← Real.exp_sum, Finset.sum_neg_distrib]
  simpa only [he] using h

#print axioms bulk_actual_ginibre_microscopic_Laplace
end
end GinibreWall
