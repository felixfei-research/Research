import RobinCornerCutSlice
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 900000
theorem corner_height_integrable (s a : ℝ) (hs : 0<s) (ha : a≤s) :
    Integrable (cornerHeight s a) volume := by
  have H : cornerHeight s a=(Ioo (-s) s).indicator (fun x=>min s (2*s-a-|x|)) := by
    funext x
    simp only [cornerHeight,indicator_apply,mem_Ioo,←abs_lt]
  rw [H,integrable_indicator_iff measurableSet_Ioo]
  have hI : IsFiniteMeasure ((volume:Measure ℝ).restrict (Ioo (-s) s)) := ⟨by simp [Real.volume_Ioo]⟩
  apply Integrable.of_bound (by fun_prop) s
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  have h := abs_lt.mpr hx
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min hs.le (by linarith))]
  exact min_le_left _ _
theorem corner_height_decompose (s a : ℝ) (hs : 0<s) (ha0 : 0≤a) (ha : a≤s) (x : ℝ) :
    cornerHeight s a x=(Ioo (-s) s).indicator (fun _=>s) x-
      (Ioo (s-a) s).indicator (fun x=>x-(s-a)) x-
      (Ioo (-s) (-(s-a))).indicator (fun x=>-x-(s-a)) x := by
  have hsa : 0≤s-a:=sub_nonneg.mpr ha
  by_cases hx : |x|<s
  · have hx' := abs_lt.mp hx
    rw [cornerHeight,if_pos hx,indicator_of_mem (show x∈Ioo (-s) s from hx')]
    by_cases hpos : s-a<x
    · have hxpos : 0≤x:=hsa.trans hpos.le
      rw [indicator_of_mem (show x∈Ioo (s-a) s from ⟨hpos,hx'.2⟩),indicator_of_notMem (show x∉Ioo (-s) (-(s-a)) from fun h=>by linarith [h.2]),
        abs_of_nonneg hxpos,min_eq_right (by linarith),sub_zero]
      ring
    · by_cases hneg : x < -(s-a)
      · have hxneg : x<0 := by linarith
        rw [indicator_of_notMem (show x∉Ioo (s-a) s from fun h=>hpos h.1),
          indicator_of_mem (show x∈Ioo (-s) (-(s-a)) from ⟨hx'.1,hneg⟩),abs_of_neg hxneg,min_eq_right (by linarith),sub_zero]
        ring
      · rw [indicator_of_notMem (show x∉Ioo (s-a) s from fun h=>hpos h.1),
          indicator_of_notMem (show x∉Ioo (-s) (-(s-a)) from fun h=>hneg h.2),
          min_eq_left (by have H:=abs_le.mpr ⟨le_of_not_gt hneg,le_of_not_gt hpos⟩; linarith),sub_zero,sub_zero]
  · rw [cornerHeight,if_neg hx,indicator_of_notMem (show x∉Ioo (-s) s from fun h=>hx (abs_lt.mpr h)),
      indicator_of_notMem (show x∉Ioo (s-a) s from fun h=>hx (abs_lt.mpr ⟨by linarith [h.1],h.2⟩)),
      indicator_of_notMem (show x∉Ioo (-s) (-(s-a)) from fun h=>hx (abs_lt.mpr ⟨h.1,by linarith [h.2]⟩)),sub_zero,sub_zero]

theorem corner_cut_area (s a : ℝ) (hs : 0<s) (ha0 : 0≤a) (ha : a≤s) :
    (volume : Measure (ℝ×ℝ)) (cornerCut s a)=ENNReal.ofReal (4*s^2-2*a^2) := by
  rw [corner_cut_measure_height s a hs ha]
  have hnon : ∀ᵐ x ∂(volume:Measure ℝ),0≤2*cornerHeight s a x :=
    ae_of_all _ (fun x=>mul_nonneg (by norm_num) (corner_height_nonnegative hs ha x))
  have hI := (corner_height_integrable s a hs ha).const_mul 2
  rw [←ofReal_integral_eq_lintegral_ofReal hI hnon]
  congr 1
  rw [integral_const_mul]
  have hD : cornerHeight s a = fun x=>(Ioo (-s) s).indicator (fun _=>s) x-
      (Ioo (s-a) s).indicator (fun x=>x-(s-a)) x-
      (Ioo (-s) (-(s-a))).indicator (fun x=>-x-(s-a)) x :=
    funext (corner_height_decompose s a hs ha0 ha)
  have hI0 : Integrable ((Ioo (-s) s).indicator (fun _=>s:ℝ→ℝ)) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((continuous_const : Continuous (fun _ : ℝ=>s)).intervalIntegrable (-s) s).1.mono_set Ioo_subset_Ioc_self
  have hI1 : Integrable ((Ioo (s-a) s).indicator (fun x=>x-(s-a))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((by fun_prop : Continuous (fun x:ℝ=>x-(s-a))).intervalIntegrable (s-a) s).1.mono_set Ioo_subset_Ioc_self
  have hI2 : Integrable ((Ioo (-s) (-(s-a))).indicator (fun x=>-x-(s-a))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact ((by fun_prop : Continuous (fun x:ℝ=>-x-(s-a))).intervalIntegrable (-s) (-(s-a))).1.mono_set Ioo_subset_Ioc_self
  let f0 : ℝ→ℝ := (Ioo (-s) s).indicator (fun _=>s)
  let f1 : ℝ→ℝ := (Ioo (s-a) s).indicator (fun x=>x-(s-a))
  let f2 : ℝ→ℝ := (Ioo (-s) (-(s-a))).indicator (fun x=>-x-(s-a))
  have hsum : (∫ x,cornerHeight s a x)=((∫ x,f0 x)-(∫ x,f1 x))-(∫ x,f2 x) := calc
    _ = ∫ x,(f0-f1) x-f2 x := by rw [hD]; rfl
    _ = (∫ x,(f0-f1) x)-(∫ x,f2 x) := integral_sub (hI0.sub hI1) hI2
    _ = _ := congrArg (fun z=>z-(∫ x,f2 x)) (integral_sub hI0 hI1)
  rw [hsum]
  unfold f0 f1 f2
  simp_rw [integral_indicator measurableSet_Ioo]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith : -s≤s)]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith : s-a≤s)]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith : -s≤-(s-a))]
  have hq1 : IntervalIntegrable (fun x:ℝ=>x) volume (s-a) s := continuous_id.intervalIntegrable _ _
  have hq2 : IntervalIntegrable (fun x:ℝ=>-x) volume (-s) (-(s-a)) := continuous_neg.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hq1 intervalIntegrable_const,intervalIntegral.integral_sub hq2 intervalIntegrable_const,
    intervalIntegral.integral_neg,intervalIntegral.integral_const,integral_id,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
#print axioms corner_height_integrable
#print axioms corner_height_decompose
#print axioms corner_cut_area
end RobinFull
