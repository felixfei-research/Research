import RobinRectangularProductTest
import RobinColumnLocalProfile
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def profileRectDerivative (K : Region 2) (u : H1 K) (η : ℝ→ℝ) (x : ℝ) :=
  planarSliceIntegral K (fun z=>η (euclideanY z)*partialMap K.carrier 0 u.val z) x
theorem profile_rect_derivative_integrable (K : Region 2) (u : H1 K) {η : ℝ→ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    Integrable (profileRectDerivative K u η) volume := by
  obtain ⟨C,hC,hB⟩:=continuous_compact_abs_bound hη.continuous hηc
  exact planar_slice_integrable K (((Lp.memLp (partialMap K.carrier 0 u.val)).integrable (by norm_num)).bdd_mul'
    (hη.continuous.comp euclideanY_lipschitz.continuous).aestronglyMeasurable (ae_of_all _ fun z=>hB (euclideanY z)))
theorem profile_rect_weak_derivative (K : Region 2) (u : H1 K) {F : ℝ→ℝ}
    (hF : H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>F (euclideanX z))
    (hFm : Measurable F) {a b : ℝ} (hFI : IntervalLocalIntegral (Ioo a b) F)
    {η : ℝ→ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηm : ∫ y,η y=1)
    (hRect : ∀ x∈Ioo a b,∀ y∈tsupport η,planeCart x y∈K.carrier) :
    IntervalWeakDerivative (Ioo a b) F (profileRectDerivative K u η) := by
  intro g hg hgc hgS
  let φ:=planarProductTest g η
  have hφ:=planar_product_smooth hg hη
  have hφc:=planar_product_compact hgc hηc
  have hφS:=planar_product_inside hgS (subset_refl _) hRect
  have H:=graph_weak K u 0 φ (hφ.of_le (by simp)) hφc hφS
  rw [bulk_pair_integral,bulk_pair_integral] at H
  have hVert := planar_product_partial_x hg hη
  change ∀ z,bulkPartial 0 φ z=deriv g (euclideanX z)*η (euclideanY z) at hVert
  simp_rw [hVert] at H
  have h1 : (∫ z,φ z*partialMap K.carrier 0 u.val z ∂BulkMeasure K.carrier)=
      ∫ x,g x*profileRectDerivative K u η x := by
    obtain ⟨C,hC,hB⟩:=continuous_compact_abs_bound hη.continuous hηc
    obtain ⟨A,hA,hG⟩:=continuous_compact_abs_bound hg.continuous hgc
    have hI : Integrable (fun z=>η (euclideanY z)*partialMap K.carrier 0 u.val z) (BulkMeasure K.carrier):=
      ((Lp.memLp (partialMap K.carrier 0 u.val)).integrable (by norm_num)).bdd_mul'
      (hη.continuous.comp euclideanY_lipschitz.continuous).aestronglyMeasurable (ae_of_all _ fun z=>hB (euclideanY z))
    have hE : (∫ z,φ z*partialMap K.carrier 0 u.val z ∂BulkMeasure K.carrier)=
        ∫ z,g (z 0)*(η (euclideanY z)*partialMap K.carrier 0 u.val z) ∂BulkMeasure K.carrier := by
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by unfold φ planarProductTest euclideanX;ring
    rw [hE,planar_slice_test K hI g hg.continuous.measurable A hG]
    rfl
  have h2 : (∫ z,deriv g (euclideanX z)*η (euclideanY z)*H1Mass K u z ∂BulkMeasure K.carrier)=
      ∫ x,deriv g x*F x := by
    have hE : (∫ z,deriv g (euclideanX z)*η (euclideanY z)*H1Mass K u z ∂BulkMeasure K.carrier)=
        ∫ z,deriv g (euclideanX z)*η (euclideanY z)*F (euclideanX z) ∂BulkMeasure K.carrier:=by
      apply integral_congr_ae
      filter_upwards [hF] with z hz
      rw [hz]
    rw [hE,←planar_zero_func_integral]
    have hEq : planarZeroFunc K (fun z=>deriv g (euclideanX z)*η (euclideanY z)*F (euclideanX z))=
        fun p : ℝ×ℝ=>(deriv g p.1*F p.1)*η p.2 := by
      funext p
      change K.carrier.indicator (fun z=>deriv g (euclideanX z)*η (euclideanY z)*F (euclideanX z)) (planeCart p.1 p.2)=_
      by_cases hp:planeCart p.1 p.2∈K.carrier
      · rw [indicator_of_mem hp]
        simp only [planeCart_x,planeCart_y]
        ring
      · rw [indicator_of_notMem hp]
        by_cases h1 : deriv g p.1=0
        · simp [h1]
        · have hx := hgS (support_deriv_subset (show p.1∈Function.support (deriv g) from h1))
          have hη0 : η p.2=0 := by
            apply Function.notMem_support.mp
            exact fun h=>hp (hRect _ hx _ (subset_tsupport _ h))
          simp [hη0]
    rw [hEq]
    change (∫ z : ℝ×ℝ, (deriv g z.1*F z.1)*η z.2 ∂((volume:Measure ℝ).prod volume))=_
    rw [integral_prod_mul (fun x=>deriv g x*F x) η,hηm,mul_one]
  change (∫ z,φ z*partialMap K.carrier 0 u.val z ∂BulkMeasure K.carrier)=
    -(∫ z,deriv g (euclideanX z)*η (euclideanY z)*H1Mass K u z ∂BulkMeasure K.carrier) at H
  rw [h1,h2] at H
  linarith
#print axioms profile_rect_derivative_integrable
#print axioms profile_rect_weak_derivative
end RobinFull
