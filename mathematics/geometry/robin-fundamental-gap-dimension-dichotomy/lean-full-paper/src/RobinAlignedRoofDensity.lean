import RobinAlignedGraphDiff
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
def alignedNormal (K : DiameterAlignedBody) (z : Point 2) := outwardCovector (alignedRobinRegion K) (alignedRobinCentered K).center z
theorem aligned_normal_support_ae (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedSurface K,‖alignedNormal K z‖=1 ∧ ∀ y∈K.carrier,alignedNormal K z (y-z)≤0 := by
  have H:=surface_covector_supports_all (alignedRobinRegion K) (alignedRobinCentered K).inside
  rw [aligned_robin_closure K] at H
  exact (surface_covector_norm_one (alignedRobinRegion K) (alignedRobinCentered K).inside).and H
theorem aligned_roof_density_pos (K : DiameterAlignedBody) :
    ∀ᵐ z ∂(alignedSurface K).restrict (alignedRoofSet K),0<alignedNy K z := by
  filter_upwards [ae_restrict_mem (aligned_roof_set_measurable K),ae_restrict_of_ae (aligned_normal_support_ae K)] with z hz hn
  have hx := hz.1
  have hz' : z=planeCart (euclideanX z) (K.roof (euclideanX z)) := by
    conv_lhs => rw [←planeCart_reconstruct z]
    rw [hz.2]
    simp [alignedRoofExt,Set.piecewise,hx]
  have H:=aligned_roof_normal_pos K hx (alignedNormal K z) hn.1 (by simpa only [←hz'] using hn.2)
  exact H
theorem aligned_roof_projected_diff (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedRoofProjected K,DifferentiableAt ℝ K.roof (euclideanX z) := by
  unfold alignedRoofProjected
  have hm : MeasurableSet {z : Point 2|DifferentiableAt ℝ K.roof (euclideanX z)} :=
    (measurableSet_of_differentiableAt ℝ K.roof).preimage euclideanX_lipschitz.continuous.measurable
  apply (ae_map_iff (aligned_roof_map_measurable K).aemeasurable hm).mpr
  simpa [alignedRoofMap] using aligned_roof_ae_diff K
theorem aligned_roof_surface_diff (K : DiameterAlignedBody) :
    ∀ᵐ z ∂(alignedSurface K).restrict (alignedRoofSet K),DifferentiableAt ℝ K.roof (euclideanX z) := by
  have H:=aligned_roof_projected_diff K
  rw [←aligned_pos_normal_eq_roof] at H
  have hh:=ae_restrict_of_ae (s:=alignedRoofSet K) H
  unfold alignedPosNormalMeasure at hh
  rw [restrict_withDensity (aligned_roof_set_measurable K)] at hh
  have hm : Measurable (fun z=>ENNReal.ofReal (alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K)
  rw [ae_withDensity_iff hm] at hh
  filter_upwards [hh,aligned_roof_density_pos K] with z hz hp
  exact hz (ENNReal.ofReal_ne_zero_iff.mpr hp)
def alignedRoofWeight (K : DiameterAlignedBody) (z : Point 2) : ℝ := Real.sqrt (1+(deriv K.roof (euclideanX z))^2)
theorem aligned_roof_weight_measurable (K : DiameterAlignedBody) : Measurable (alignedRoofWeight K) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.add (((measurable_deriv K.roof).comp euclideanX_lipschitz.continuous.measurable).pow_const 2))
theorem aligned_roof_density_inverse (K : DiameterAlignedBody) :
    ∀ᵐ z ∂(alignedSurface K).restrict (alignedRoofSet K),alignedNy K z*alignedRoofWeight K z=1 := by
  filter_upwards [ae_restrict_mem (aligned_roof_set_measurable K),ae_restrict_of_ae (aligned_normal_support_ae K),
    aligned_roof_surface_diff K] with z hz hn hd
  have hx := hz.1
  have hz' : z=planeCart (euclideanX z) (K.roof (euclideanX z)) := by
    conv_lhs => rw [←planeCart_reconstruct z]
    rw [hz.2]
    simp [alignedRoofExt,Set.piecewise,hx]
  exact aligned_roof_normal_slope K hx hd.hasDerivAt (alignedNormal K z) hn.1 (by simpa only [←hz'] using hn.2)
theorem aligned_roof_surface_eq_weight (K : DiameterAlignedBody) :
    (alignedSurface K).restrict (alignedRoofSet K)=(alignedRoofProjected K).withDensity (fun z=>ENNReal.ofReal (alignedRoofWeight K z)) := by
  have hm : Measurable (fun z=>ENNReal.ofReal (alignedNy K z)) := ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K)
  have hw : Measurable (fun z=>ENNReal.ofReal (alignedRoofWeight K z)) := ENNReal.measurable_ofReal.comp (aligned_roof_weight_measurable K)
  have hR : (alignedRoofProjected K).restrict (alignedRoofSet K)=alignedRoofProjected K :=
    Measure.restrict_eq_self_of_ae_mem (aligned_roof_projected_ae K)
  rw [←hR,←aligned_pos_normal_eq_roof]
  unfold alignedPosNormalMeasure
  rw [restrict_withDensity (aligned_roof_set_measurable K),←withDensity_mul _ hm hw]
  symm
  have hh : (fun z=>ENNReal.ofReal (alignedNy K z)) * (fun z=>ENNReal.ofReal (alignedRoofWeight K z))
      =ᶠ[ae ((alignedSurface K).restrict (alignedRoofSet K))] (fun _=>1) := by
    filter_upwards [aligned_roof_density_pos K,aligned_roof_density_inverse K] with z hp hi
    change ENNReal.ofReal (alignedNy K z)*ENNReal.ofReal (alignedRoofWeight K z)=1
    rw [←ENNReal.ofReal_mul hp.le,hi,ENNReal.ofReal_one]
  rw [withDensity_congr_ae hh]
  exact withDensity_one
#print axioms aligned_normal_support_ae
#print axioms aligned_roof_density_pos
#print axioms aligned_roof_projected_diff
#print axioms aligned_roof_surface_diff
#print axioms aligned_roof_weight_measurable
#print axioms aligned_roof_density_inverse
#print axioms aligned_roof_surface_eq_weight
end RobinFull
