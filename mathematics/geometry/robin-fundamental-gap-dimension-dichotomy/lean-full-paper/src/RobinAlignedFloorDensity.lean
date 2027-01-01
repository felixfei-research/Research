import RobinAlignedRoofDensity
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
theorem aligned_floor_density_pos (K : DiameterAlignedBody) :
    ∀ᵐ z ∂(alignedSurface K).restrict (alignedFloorSet K),0< -alignedNy K z := by
  filter_upwards [ae_restrict_mem (aligned_floor_set_measurable K),ae_restrict_of_ae (aligned_normal_support_ae K)] with z hz hn
  have hx := hz.1
  have hz' : z=planeCart (euclideanX z) (K.floor (euclideanX z)) := by
    conv_lhs => rw [←planeCart_reconstruct z]
    rw [hz.2]
    simp [alignedFloorExt,Set.piecewise,hx]
  have H:=aligned_floor_normal_neg K hx (alignedNormal K z) hn.1 (by simpa only [←hz'] using hn.2)
  exact neg_pos.mpr H
theorem aligned_floor_projected_diff (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedFloorProjected K,DifferentiableAt ℝ K.floor (euclideanX z) := by
  unfold alignedFloorProjected
  have hm : MeasurableSet {z : Point 2|DifferentiableAt ℝ K.floor (euclideanX z)} :=
    (measurableSet_of_differentiableAt ℝ K.floor).preimage euclideanX_lipschitz.continuous.measurable
  apply (ae_map_iff (aligned_floor_map_measurable K).aemeasurable hm).mpr
  simpa [alignedFloorMap] using aligned_floor_ae_diff K
theorem aligned_floor_surface_diff (K : DiameterAlignedBody) :
    ∀ᵐ z ∂(alignedSurface K).restrict (alignedFloorSet K),DifferentiableAt ℝ K.floor (euclideanX z) := by
  have H:=aligned_floor_projected_diff K
  rw [←aligned_neg_normal_eq_floor] at H
  have hh:=ae_restrict_of_ae (s:=alignedFloorSet K) H
  unfold alignedNegNormalMeasure at hh
  rw [restrict_withDensity (aligned_floor_set_measurable K)] at hh
  have hm : Measurable (fun z=>ENNReal.ofReal (-alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K).neg
  rw [ae_withDensity_iff hm] at hh
  filter_upwards [hh,aligned_floor_density_pos K] with z hz hp
  exact hz (ENNReal.ofReal_ne_zero_iff.mpr hp)
def alignedFloorWeight (K : DiameterAlignedBody) (z : Point 2) : ℝ := Real.sqrt (1+(deriv K.floor (euclideanX z))^2)
theorem aligned_floor_weight_measurable (K : DiameterAlignedBody) : Measurable (alignedFloorWeight K) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.add (((measurable_deriv K.floor).comp euclideanX_lipschitz.continuous.measurable).pow_const 2))
theorem aligned_floor_density_inverse (K : DiameterAlignedBody) :
    ∀ᵐ z ∂(alignedSurface K).restrict (alignedFloorSet K),(-alignedNy K z)*alignedFloorWeight K z=1 := by
  filter_upwards [ae_restrict_mem (aligned_floor_set_measurable K),ae_restrict_of_ae (aligned_normal_support_ae K),
    aligned_floor_surface_diff K] with z hz hn hd
  have hx := hz.1
  have hz' : z=planeCart (euclideanX z) (K.floor (euclideanX z)) := by
    conv_lhs => rw [←planeCart_reconstruct z]
    rw [hz.2]
    simp [alignedFloorExt,Set.piecewise,hx]
  exact aligned_floor_normal_slope K hx hd.hasDerivAt (alignedNormal K z) hn.1 (by simpa only [←hz'] using hn.2)
theorem aligned_floor_surface_eq_weight (K : DiameterAlignedBody) :
    (alignedSurface K).restrict (alignedFloorSet K)=(alignedFloorProjected K).withDensity (fun z=>ENNReal.ofReal (alignedFloorWeight K z)) := by
  have hm : Measurable (fun z=>ENNReal.ofReal (-alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K).neg
  have hw : Measurable (fun z=>ENNReal.ofReal (alignedFloorWeight K z)) := ENNReal.measurable_ofReal.comp (aligned_floor_weight_measurable K)
  have hR : (alignedFloorProjected K).restrict (alignedFloorSet K)=alignedFloorProjected K :=
    Measure.restrict_eq_self_of_ae_mem (aligned_floor_projected_ae K)
  rw [←hR,←aligned_neg_normal_eq_floor]
  unfold alignedNegNormalMeasure
  rw [restrict_withDensity (aligned_floor_set_measurable K),←withDensity_mul _ hm hw]
  symm
  have hh : (fun z=>ENNReal.ofReal (-alignedNy K z)) * (fun z=>ENNReal.ofReal (alignedFloorWeight K z))
      =ᶠ[ae ((alignedSurface K).restrict (alignedFloorSet K))] (fun _=>1) := by
    filter_upwards [aligned_floor_density_pos K,aligned_floor_density_inverse K] with z hp hi
    change ENNReal.ofReal (-alignedNy K z)*ENNReal.ofReal (alignedFloorWeight K z)=1
    rw [←ENNReal.ofReal_mul hp.le,hi,ENNReal.ofReal_one]
  rw [withDensity_congr_ae hh]
  exact withDensity_one
#print axioms aligned_floor_density_pos
#print axioms aligned_floor_projected_diff
#print axioms aligned_floor_surface_diff
#print axioms aligned_floor_weight_measurable
#print axioms aligned_floor_density_inverse
#print axioms aligned_floor_surface_eq_weight
end RobinFull
