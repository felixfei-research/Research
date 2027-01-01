import RobinCrossCutVolumeSplit
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 900000
theorem abs_add_sub_max (x y : ℝ) : max |x+y| |x-y|=|x|+|y| := by
  rcases le_or_gt 0 x with hx|hx <;> rcases le_or_gt 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy),max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
  · rw [abs_of_nonneg hx,abs_of_neg hy,abs_of_nonneg (by linarith : 0≤x-y),max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_neg hx,abs_of_nonneg hy,abs_of_neg (by linarith : x-y<0),max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring
  · rw [abs_of_neg hx,abs_of_neg hy,abs_of_neg (by linarith : x+y<0),max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    ring

def cornerHeight (s a x : ℝ) : ℝ := if |x|<s then min s (2*s-a-|x|) else 0
theorem corner_cut_vertical_slice (s a x : ℝ) :
    {y : ℝ | (x,y)∈cornerCut s a}=Ioo (-cornerHeight s a x) (cornerHeight s a x) := by
  ext y
  have H : (|x+y|<2*s-a ∧ |x-y|<2*s-a)↔|x|+|y|<2*s-a := by rw [←abs_add_sub_max,max_lt_iff]
  simp only [cornerCut,Set.mem_setOf_eq,H,mem_Ioo,←abs_lt]
  unfold cornerHeight
  by_cases hx:|x|<s
  · simp only [hx,if_true,true_and,lt_min_iff]
    constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩
  · simp [hx,not_lt.mpr (abs_nonneg y)]
theorem corner_height_nonnegative {s a : ℝ} (hs : 0<s) (ha : a≤s) (x : ℝ) : 0≤cornerHeight s a x := by
  unfold cornerHeight
  split
  · exact le_min hs.le (by linarith)
  · exact le_rfl
theorem corner_cut_measure_height (s a : ℝ) (hs : 0<s) (ha : a≤s) :
    (volume : Measure (ℝ×ℝ)) (cornerCut s a)=∫⁻ x : ℝ,ENNReal.ofReal (2*cornerHeight s a x) := by
  change ((volume : Measure ℝ).prod volume) (cornerCut s a)=_
  rw [Measure.prod_apply (corner_cut_measurable s a)]
  apply lintegral_congr
  intro x
  change volume {y : ℝ | (x,y)∈cornerCut s a}=_
  rw [corner_cut_vertical_slice,Real.volume_Ioo]
  congr 1
  ring
theorem corner_height_measurable (s a : ℝ) : Measurable (cornerHeight s a) := by
  unfold cornerHeight
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    (measurable_const.min ((measurable_const.sub continuous_abs.measurable))) measurable_const
#print axioms abs_add_sub_max
#print axioms corner_cut_vertical_slice
#print axioms corner_cut_measure_height
#print axioms corner_height_measurable
end RobinFull
