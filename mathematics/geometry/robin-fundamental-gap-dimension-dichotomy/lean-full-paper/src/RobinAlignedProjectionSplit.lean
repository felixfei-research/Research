import RobinAlignedProjectionMeasure
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem positive_measure_split_unique {X : Type*} [MeasurableSpace X] {a b c d : Measure X} {S T : Set X}
    (ha : a.restrict S=a) (hb : b.restrict S=0) (hc : c.restrict T=c) (hd : d.restrict T=0)
    (H : a+d=b+c) : a=c := by
  apply le_antisymm
  · have H' := congrArg (fun m : Measure X=>m.restrict S) H
    change (a+d).restrict S=(b+c).restrict S at H'
    rw [Measure.restrict_add,Measure.restrict_add,ha,hb,zero_add] at H'
    exact (Measure.le_add_right le_rfl).trans (H'.le.trans Measure.restrict_le_self)
  · have H' := congrArg (fun m : Measure X=>m.restrict T) H
    change (a+d).restrict T=(b+c).restrict T at H'
    rw [Measure.restrict_add,Measure.restrict_add,hc,hd,add_zero] at H'
    exact (Measure.le_add_left le_rfl).trans (H'.ge.trans Measure.restrict_le_self)
theorem aligned_pos_normal_ae (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedPosNormalMeasure K,0<alignedNy K z := by
  unfold alignedPosNormalMeasure
  rw [ae_withDensity_iff (show Measurable (fun z=>ENNReal.ofReal (alignedNy K z)) from ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K))]
  exact ae_of_all _ fun z hz=>ENNReal.ofReal_ne_zero_iff.mp hz
theorem aligned_neg_normal_ae (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedNegNormalMeasure K,alignedNy K z<0 := by
  unfold alignedNegNormalMeasure
  rw [ae_withDensity_iff (show Measurable (fun z=>ENNReal.ofReal (-alignedNy K z)) from ENNReal.measurable_ofReal.comp (aligned_Ny_measurable K).neg)]
  exact ae_of_all _ fun z hz=>neg_pos.mp (ENNReal.ofReal_ne_zero_iff.mp hz)
theorem aligned_roof_projected_ae (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedRoofProjected K,z∈alignedRoofSet K := by
  unfold alignedRoofProjected
  change ∀ᵐ z ∂Measure.map (alignedRoofMap K) (volume.restrict (Ioo (0:ℝ) 1)), euclideanX z∈Ioo (0:ℝ) 1 ∧ euclideanY z=alignedRoofExt K (euclideanX z)
  rw [ae_map_iff (aligned_roof_map_measurable K).aemeasurable (aligned_roof_set_measurable K)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact ⟨hx,rfl⟩
theorem aligned_floor_projected_ae (K : DiameterAlignedBody) :
    ∀ᵐ z ∂alignedFloorProjected K,z∈alignedFloorSet K := by
  unfold alignedFloorProjected
  change ∀ᵐ z ∂Measure.map (alignedFloorMap K) (volume.restrict (Ioo (0:ℝ) 1)), euclideanX z∈Ioo (0:ℝ) 1 ∧ euclideanY z=alignedFloorExt K (euclideanX z)
  rw [ae_map_iff (aligned_floor_map_measurable K).aemeasurable (aligned_floor_set_measurable K)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact ⟨hx,rfl⟩
theorem aligned_roof_floor_disjoint (K : DiameterAlignedBody) : Disjoint (alignedRoofSet K) (alignedFloorSet K) := by
  rw [Set.disjoint_left]
  intro z hz hZ
  have hx : euclideanX z∈Ioo (0:ℝ) 1:=hz.1
  have H:=hz.2.symm.trans hZ.2
  unfold alignedRoofExt alignedFloorExt at H
  simp [Set.piecewise,hx] at H
  exact (aligned_width_positive K hx).ne H.symm
theorem aligned_pos_normal_eq_roof (K : DiameterAlignedBody) :
    alignedPosNormalMeasure K=alignedRoofProjected K := by
  have ha := Measure.restrict_eq_self_of_ae_mem (s:={z|0<alignedNy K z}) (aligned_pos_normal_ae K)
  have hb : (alignedNegNormalMeasure K).restrict {z|0<alignedNy K z}=0 := by
    apply Measure.restrict_eq_zero.mpr
    have H : ∀ᵐ z ∂alignedNegNormalMeasure K,z∉{z|0<alignedNy K z} :=
      (aligned_neg_normal_ae K).mono fun _ h=> not_lt.mpr h.le
    simpa only [ae_iff,mem_setOf_eq,not_not] using H
  have hc:=Measure.restrict_eq_self_of_ae_mem (aligned_roof_projected_ae K)
  have hd : (alignedFloorProjected K).restrict (alignedRoofSet K)=0 := by
    apply Measure.restrict_eq_zero.mpr
    have H : ∀ᵐ z ∂alignedFloorProjected K,z∉alignedRoofSet K:=
      (aligned_floor_projected_ae K).mono fun z hz hr=>(Set.disjoint_left.mp (aligned_roof_floor_disjoint K)) hr hz
    simpa only [ae_iff,not_not] using H
  exact positive_measure_split_unique ha hb hc hd (aligned_vertical_signed_measure K)
theorem aligned_neg_normal_eq_floor (K : DiameterAlignedBody) :
    alignedNegNormalMeasure K=alignedFloorProjected K := by
  have ha := Measure.restrict_eq_self_of_ae_mem (s:={z|alignedNy K z<0}) (aligned_neg_normal_ae K)
  have hb : (alignedPosNormalMeasure K).restrict {z|alignedNy K z<0}=0 := by
    apply Measure.restrict_eq_zero.mpr
    have H : ∀ᵐ z ∂alignedPosNormalMeasure K,z∉{z|alignedNy K z<0} :=
      (aligned_pos_normal_ae K).mono fun _ h=> not_lt.mpr h.le
    simpa only [ae_iff,mem_setOf_eq,not_not] using H
  have hc:=Measure.restrict_eq_self_of_ae_mem (aligned_floor_projected_ae K)
  have hd : (alignedRoofProjected K).restrict (alignedFloorSet K)=0 := by
    apply Measure.restrict_eq_zero.mpr
    have H : ∀ᵐ z ∂alignedRoofProjected K,z∉alignedFloorSet K:=
      (aligned_roof_projected_ae K).mono fun z hz hr=>(Set.disjoint_left.mp (aligned_roof_floor_disjoint K)) hz hr
    simpa only [ae_iff,not_not] using H
  exact positive_measure_split_unique ha hb hc hd (aligned_vertical_signed_measure K).symm
#print axioms positive_measure_split_unique
#print axioms aligned_pos_normal_ae
#print axioms aligned_neg_normal_ae
#print axioms aligned_roof_projected_ae
#print axioms aligned_floor_projected_ae
#print axioms aligned_roof_floor_disjoint
#print axioms aligned_pos_normal_eq_roof
#print axioms aligned_neg_normal_eq_floor
end RobinFull
