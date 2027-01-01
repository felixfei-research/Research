import RobinBoundedThinReadout
import RobinFluxNormalizedBound
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem bounded_thin_flux_test_scale (K : DiameterAlignedBody) (u v : H1 (alignedRobinRegion K))
    {g : ℝ→ℝ} (hg : Measurable g) :
    (∫ z,g (euclideanX z)*planarFluxField (boundedThinRegion K) (boundedThinLift K u) (boundedThinLift K v) z
      ∂BulkMeasure (boundedThinRegion K).carrier)=
      ∫ z,g (euclideanX z)*planarFluxField (alignedRobinRegion K) u v z ∂BulkMeasure (alignedRobinRegion K).carrier := by
  let J:=alignedRobinRegion K
  let D:=boundedThinRegion K
  let e:=alignedThickness K
  have he : 0<e:=(aligned_thickness_spec K).2.1
  have hu:=anisotropic_normalized_mass_ae J 0 1 e zero_lt_one he u
  have hv:=anisotropic_normalized_mass_ae J 0 1 e zero_lt_one he v
  have hdu:=anisotropic_normalized_partial_ae J 0 1 e zero_lt_one he u 0
  have hdv:=anisotropic_normalized_partial_ae J 0 1 e zero_lt_one he v 0
  simp only [one_mul] at hu hv
  simp [anisotropicFactor] at hdu hdv
  let F:=fun z=>g (euclideanX z)*planarFluxField J u v z
  have hEq : (∫ z,g (euclideanX z)*planarFluxField D (boundedThinLift K u) (boundedThinLift K v) z ∂BulkMeasure D.carrier)=
      ∫ z,e*F (anisotropicPull 0 1 e z) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [hu,hv,hdu,hdv] with z hu hv hdu hdv
    change H1Mass D (boundedThinLift K u) z=Real.sqrt e*H1Mass J u (anisotropicPull 0 1 e z) at hu
    change H1Mass D (boundedThinLift K v) z=Real.sqrt e*H1Mass J v (anisotropicPull 0 1 e z) at hv
    change partialMap D.carrier 0 (boundedThinLift K u).val z=Real.sqrt e*partialMap J.carrier 0 u.val (anisotropicPull 0 1 e z) at hdu
    change partialMap D.carrier 0 (boundedThinLift K v).val z=Real.sqrt e*partialMap J.carrier 0 v.val (anisotropicPull 0 1 e z) at hdv
    unfold planarFluxField F
    change (g (euclideanX z)*(_*_ - _*_))=_
    rw [hu,hv,hdu,hdv]
    simp only [F,planarFluxField]
    have hx : euclideanX (anisotropicPull 0 1 e z)=euclideanX z:=by simp [anisotropicPull,planeCart_x]
    rw [hx]
    ring_nf
    rw [Real.sq_sqrt he.le]
    ring
  have hm : Measurable F := (hg.comp euclideanX_lipschitz.continuous.measurable).mul
    (((Lp.stronglyMeasurable (H1Mass J u)).measurable.mul (Lp.stronglyMeasurable (partialMap J.carrier 0 v.val)).measurable).sub
      ((Lp.stronglyMeasurable (H1Mass J v)).measurable.mul (Lp.stronglyMeasurable (partialMap J.carrier 0 u.val)).measurable))
  rw [hEq,integral_const_mul,bounded_thin_pull_integral K hm,←mul_assoc,mul_inv_cancel₀ he.ne',one_mul]
theorem bounded_thin_flux_small (K : DiameterAlignedBody) {β E₁ E₂ : ℝ} {u v : H1 (alignedRobinRegion K)}
    (hu : WeakRobinEigen (alignedRobinCentered K) β E₁ u) (hv : WeakRobinEigen (alignedRobinCentered K) β E₂ v)
    (hU : ‖H1Mass (alignedRobinRegion K) u‖=1) (hV : ‖H1Mass (alignedRobinRegion K) v‖=1)
    {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    |∫ z,g (euclideanX z)*planarFluxField (boundedThinRegion K) (boundedThinLift K u) (boundedThinLift K v) z
      ∂BulkMeasure (boundedThinRegion K).carrier|≤|E₂-E₁| *(∫ x,|g x|) := by
  rw [bounded_thin_flux_test_scale K u v hg.continuous.measurable]
  obtain ⟨C,hC,hgB⟩:=continuous_compact_abs_bound hg.continuous hc
  change |∫ z,g (z 0)*planarFluxField (alignedRobinRegion K) u v z ∂BulkMeasure (alignedRobinRegion K).carrier|≤_
  rw [planar_slice_test (alignedRobinRegion K) (planar_flux_field_integrable _ u v) g hg.continuous.measurable C hgB]
  exact planar_flux_normalized_bound (alignedRobinCentered K) hu hv hU hV hg hc
#print axioms bounded_thin_flux_test_scale
#print axioms bounded_thin_flux_small
end RobinFull
