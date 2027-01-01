import RobinCornerArea
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 900000
theorem cross_box_volume (n : ℕ) {s : ℝ} (hs : 0<s) :
    (volume : Measure (Point n)) (crossBox n s)=ENNReal.ofReal ((2*s)^n) := by
  let e := EuclideanSpace.measurableEquiv (Fin n)
  have H := EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  have he : e ⁻¹' (Set.pi univ (fun _ : Fin n=>Ioo (-s) s))=crossBox n s := by
    ext z
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,crossBox,mem_setOf_eq,mem_Ioo,←abs_lt] <;> rfl
  rw [←he,H.measure_preimage (MeasurableSet.pi finite_univ.countable (fun _ _=>measurableSet_Ioo)).nullMeasurableSet,volume_pi_pi]
  simp only [Real.volume_Ioo,sub_neg_eq_add,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←ENNReal.ofReal_pow (by positivity : 0≤s+s)]
  congr 1
  ring
theorem cross_cut_box_volume (k : ℕ) {s a : ℝ} (hs : 0<s) (ha0 : 0≤a) (ha : a≤s) :
    (volume : Measure (Point (k+2))) (crossCutBox k s a)=ENNReal.ofReal ((4*s^2-2*a^2)*(2*s)^k) := by
  rw [←split_first_two_set, (split_first_two_preserves k).measure_preimage
    ((corner_cut_measurable s a).prod (cross_box_measurable k s)).nullMeasurableSet]
  change ((volume : Measure (ℝ×ℝ)).prod (volume : Measure (Point k))) (cornerCut s a×ˢcrossBox k s)=_
  rw [Measure.prod_prod,corner_cut_area s a hs ha0 ha,cross_box_volume k hs,←ENNReal.ofReal_mul]
  nlinarith [sq_nonneg (s-a),mul_nonneg ha0 (sub_nonneg.mpr ha)]
theorem cross_cut_volume_real (k : ℕ) {a : ℝ} (ha0 : 0≤a) (ha : a≤1/10) :
    (BulkMeasure (crossCutRegion k a ha).carrier).real univ=(4-2*a^2)*(2:ℝ)^k := by
  unfold Measure.real BulkMeasure
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have he : (crossCutRegion k a ha).carrier=crossCutBox k 1 a := by
    ext z
    simp [crossCutRegion,crossCut,crossCutBox]
  rw [he]
  rw [cross_cut_box_volume k (by norm_num) ha0 (by linarith)]
  rw [ENNReal.toReal_ofReal]
  · ring
  · exact mul_nonneg (by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]) (by positivity)
#print axioms cross_box_volume
#print axioms cross_cut_box_volume
#print axioms cross_cut_volume_real
end RobinFull
