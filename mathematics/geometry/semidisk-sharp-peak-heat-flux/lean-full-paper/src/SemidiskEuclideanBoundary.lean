import SemidiskHausdorffBound
import SteklovConvexCellMeasure
import SteklovSquareDirectionCover
noncomputable section
open Set Metric MeasureTheory SharpSteklov
open scoped ENNReal NNReal Topology
namespace SemidiskPhysical

def physicalCoord : Plane ≃ₜ Point where
  toEquiv:=euclideanCoordinates.toEquiv
  continuous_toFun:=euclideanCoordinates_lipschitz.continuous
  continuous_invFun:=by
    apply (LipschitzWith.of_dist_le_mul (K:=2) (f:=euclideanCoordinates.symm) ?_).continuous
    intro p q
    rw [DiameterAlignedBody.euclideanCoordinates_symm_eq_planeCart,DiameterAlignedBody.euclideanCoordinates_symm_eq_planeCart]
    have H:=planeCart_dist_sq p.1 p.2 q.1 q.2
    have hx:|p.1-q.1|≤dist p q:=le_max_left _ _
    have hy:|p.2-q.2|≤dist p q:=le_max_right _ _
    have hxx:=sq_le_sq.mpr (show |p.1-q.1|≤|dist p q| by rwa [abs_of_nonneg dist_nonneg])
    have hyy:=sq_le_sq.mpr (show |p.2-q.2|≤|dist p q| by rwa [abs_of_nonneg dist_nonneg])
    simp only [sq_abs] at hxx hyy
    norm_num
    nlinarith [dist_nonneg (x:=planeCart p.1 p.2) (y:=planeCart q.1 q.2),dist_nonneg (x:=p) (y:=q)]

def euclideanBoundaryMeasure (Ω : Set Point) : Measure Point :=
  (Measure.map euclideanCoordinates (Measure.hausdorffMeasure 1)).restrict (frontier Ω)

theorem cartesian_hausdorff_le_euclidean (S:Set Point) (hS:MeasurableSet S) :
    Measure.hausdorffMeasure 1 S ≤ (Measure.map euclideanCoordinates (Measure.hausdorffMeasure 1)) S := by
  rw [Measure.map_apply euclideanCoordinates.measurable hS]
  have H:=euclideanCoordinates_lipschitz.hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one (euclideanCoordinates ⁻¹' S)
  rwa [ENNReal.coe_one,ENNReal.one_rpow,one_mul,euclideanCoordinates.surjective.image_preimage S] at H

theorem greenMeasure_euclidean_dom {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    ∃ B:ℝ,0<B∧greenBoundaryMeasure ho hb hn hconv u hu ≤ ENNReal.ofReal B • euclideanBoundaryMeasure Ω := by
  obtain ⟨B,hB,h⟩:=greenMeasure_small_ball_bound ho hb hn hconv u hu
  refine ⟨B,hB,?_⟩
  let μ:=greenBoundaryMeasure ho hb hn hconv u hu
  have H:=small_ball_hausdorff_dom μ hB h
  have he:μ.restrict (frontier Ω)=μ:=Measure.restrict_eq_self_of_ae_mem (greenMeasure_ae_boundary ho hb hn hconv u hu)
  apply Measure.le_iff.2
  intro S hS
  change μ S≤_
  rw [←he,Measure.restrict_apply hS]
  have hh:=Measure.le_iff.mp H (S∩frontier Ω) (hS.inter isClosed_frontier.measurableSet)
  rw [Measure.smul_apply,smul_eq_mul] at hh
  exact hh.trans (by
    rw [Measure.smul_apply,smul_eq_mul,euclideanBoundaryMeasure,Measure.restrict_apply hS]
    exact mul_le_mul_left' (cartesian_hausdorff_le_euclidean _ (hS.inter isClosed_frontier.measurableSet)) _)

#print axioms cartesian_hausdorff_le_euclidean
#print axioms greenMeasure_euclidean_dom
end SemidiskPhysical
