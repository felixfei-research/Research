import RobinAlignedSliceFubini
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 900000
theorem even_root_continuous_all : Continuous evenRoot := by
  rw [continuous_iff_continuousAt]
  intro η
  rcases lt_trichotomy η 0 with h|h|h
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [gt_mem_nhds h] with x hx
    simp [evenRoot,hx.not_gt]
  · subst η; exact evenRoot_continuousAt_zero
  · exact evenRoot_continuousAt η h
theorem odd_root_continuous_all : Continuous oddRoot := by
  rw [continuous_iff_continuousAt]
  intro η
  rcases lt_trichotomy η 0 with h|h|h
  · apply (continuousAt_const (y:=(π/2:ℝ))).congr
    filter_upwards [gt_mem_nhds h] with x hx
    simp [oddRoot,hx.not_gt]
  · subst η; exact oddRoot_continuousAt_zero
  · exact oddRoot_continuousAt η h
theorem measurable_slice_shift_mode {X : Type*} [MeasurableSpace X] {l r t : X→ℝ}
    (hl : Measurable l) (hr : Measurable r) (ht : Measurable t) (β : ℝ) :
    Measurable (fun x=>sliceShiftMode (l x) (r x) β (t x)) := by
  unfold sliceShiftMode sliceCosMode sliceHalfWidth sliceCenter
  have hA := (hr.sub hl).div_const 2
  have hC := (hl.add hr).div_const 2
  exact continuous_cos.measurable.comp
    (((even_root_continuous_all.measurable.comp (hA.mul_const β)).div hA).mul (ht.sub hC))
theorem measurable_slice_ground {X : Type*} [MeasurableSpace X] {l r : X→ℝ}
    (hl : Measurable l) (hr : Measurable r) (β : ℝ) : Measurable (fun x=>sliceGroundEnergy (l x) (r x) β) := by
  unfold sliceGroundEnergy sliceHalfWidth
  have hA := (hr.sub hl).div_const 2
  exact ((even_root_continuous_all.measurable.comp (hA.mul_const β)).div hA).pow_const 2
theorem measurable_slice_gap {X : Type*} [MeasurableSpace X] {l r : X→ℝ}
    (hl : Measurable l) (hr : Measurable r) (β : ℝ) : Measurable (fun x=>sliceGapEnergy (l x) (r x) β) := by
  unfold sliceGapEnergy sliceHalfWidth
  have hA := (hr.sub hl).div_const 2
  exact (((odd_root_continuous_all.measurable.comp (hA.mul_const β)).div hA).pow_const 2).sub (measurable_slice_ground hl hr β)
theorem measurable_slice_integral {l r : ℝ→ℝ} (hl : Measurable l) (hr : Measurable r)
    {F : ℝ×ℝ→ℝ} (hF : Measurable F) :
    Measurable (fun x=>∫ y in Ioo (l x) (r x),F (x,y)) := by
  let S : Set (ℝ×ℝ):={p|l p.1<p.2 ∧ p.2<r p.1}
  have hS : MeasurableSet S:=
    (measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter (measurableSet_lt measurable_snd (hr.comp measurable_fst))
  have H : StronglyMeasurable (S.indicator F):=(hF.indicator hS).stronglyMeasurable
  have HH : StronglyMeasurable (fun x=>∫ y,S.indicator F (x,y)) :=
    StronglyMeasurable.integral_prod_right (ν:=volume) (f:=fun x y=>S.indicator F (x,y)) H
  have he (x : ℝ) : (fun y=>S.indicator F (x,y))=(Ioo (l x) (r x)).indicator (fun y=>F (x,y)) := by
    funext y
    by_cases h : y∈Ioo (l x) (r x)
    · rw [indicator_of_mem h,indicator_of_mem (show (x,y)∈S from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show (x,y)∉S from h)]
  simp_rw [he,integral_indicator measurableSet_Ioo] at HH
  exact HH.measurable
#print axioms even_root_continuous_all
#print axioms odd_root_continuous_all
#print axioms measurable_slice_shift_mode
#print axioms measurable_slice_ground
#print axioms measurable_slice_gap
#print axioms measurable_slice_integral
end RobinFull
