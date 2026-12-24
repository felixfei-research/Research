import LiebActualPhysicalSewnStrongEndpoint

/-! One-dimensional reflection cost on a symmetric interval, the core of
an elementary coordinate-swap proof of the paper's antisymmetric tube
Poincare estimate. This is the actual Hilbert-valued FTC and localized
Cauchy-Schwarz bound, not an asserted Poincare inequality. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem actual_reflection_line_increment (f D : ℝ→H) (hD : MemLp D 2)
    (hd : ∀ t,HasDerivAt f (D t) t)
    (a t : ℝ) (ha : 0≤a) (ht : 0≤t) (hT : t≤a) :
    ‖f t-f (-t)‖^2≤(2*a)*(∫ z in Icc (-a) a,‖D z‖^2) := by
  let μ : Measure ℝ := volume.restrict (Icc (-t) t)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hi : IntegrableOn D (Icc (-t) t) := (hD.restrict _).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hst : -t≤t := by linarith
  have hI : IntervalIntegrable D volume (-t) t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hi.mono_set Ioc_subset_Icc_self)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) hI
  rw [intervalIntegral.integral_of_le hst,←integral_Icc_eq_integral_Ioc] at hFTC
  let g : ℝ→ℝ := (Icc (-a) a).indicator (fun x=>‖D x‖)
  have hg : MemLp g 2 := hD.norm.indicator measurableSet_Icc
  have hEq : (∫ z in Icc (-t) t,‖D z‖) = ∫ z in Icc (-t) t,|g z| := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hz' : z∈Icc (-a) a := ⟨by linarith [hz.1],hz.2.trans hT⟩
    simp [g,indicator_of_mem hz',abs_of_nonneg (norm_nonneg _)]
  have hGS : (∫ z,(g z)^2) = ∫ z in Icc (-a) a,‖D z‖^2 := by
    rw [←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z∈Icc (-a) a <;> simp [g,hz]
  have hC := actual_L2_abs_integral_Icc g hg (-t) t hst
  rw [←hEq,hGS] at hC
  have hJ : 0≤∫ z in Icc (-a) a,‖D z‖^2 := integral_nonneg fun _=>sq_nonneg _
  have hNorm : ‖f t-f (-t)‖≤Real.sqrt (∫ z in Icc (-a) a,‖D z‖^2)*Real.sqrt (t-(-t)) := calc
    _=‖∫ z in Icc (-t) t,D z‖ := by rw [hFTC]
    _≤∫ z in Icc (-t) t,‖D z‖ := norm_integral_le_integral_norm _
    _≤_ := hC
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hNorm
  rw [mul_pow,Real.sq_sqrt hJ,Real.sq_sqrt (sub_nonneg.mpr hst)] at hs
  exact hs.trans (by nlinarith only [mul_le_mul_of_nonneg_left hT hJ])

theorem actual_reflection_line_pointwise (f D : ℝ→H) (hD : MemLp D 2)
    (hd : ∀ t,HasDerivAt f (D t) t) (a : ℝ) (ha : 0≤a) (t : ℝ) (ht : t∈Icc (-a) a) :
    ‖f t-f (-t)‖^2≤(2*a)*(∫ z in Icc (-a) a,‖D z‖^2) := by
  by_cases h : 0≤t
  · exact actual_reflection_line_increment f D hD hd a t ha h ht.2
  · have h' := actual_reflection_line_increment f D hD hd a (-t) ha (by linarith) (by linarith [ht.1])
    simpa only [neg_neg,norm_sub_rev] using h'

theorem actual_reflection_line_integrated (f D : ℝ→H) (hf : Continuous f) (hD : MemLp D 2)
    (hd : ∀ t,HasDerivAt f (D t) t) (a : ℝ) (ha : 0≤a) :
    (∫ t in Icc (-a) a,‖f t-f (-t)‖^2)≤(4*a^2)*(∫ z in Icc (-a) a,‖D z‖^2) := by
  let I := Icc (-a) a
  let K := 2*a*(∫ z in I,‖D z‖^2)
  have hI : IntegrableOn (fun t=>‖f t-f (-t)‖^2) I :=
    ((hf.sub (hf.comp continuous_neg)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hConst : IntegrableOn (fun _ : ℝ=>K) I := integrableOn_const isCompact_Icc.measure_ne_top
  have hBound : (∫ t in I,‖f t-f (-t)‖^2)≤∫ _ in I,K :=
    setIntegral_mono_on hI hConst measurableSet_Icc (fun t ht=>actual_reflection_line_pointwise f D hD hd a ha t ht)
  calc
    _≤_ := hBound
    _=_ := by
      rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤a-(-a)),smul_eq_mul]
      unfold K
      ring

#print axioms actual_reflection_line_increment
#print axioms actual_reflection_line_pointwise
#print axioms actual_reflection_line_integrated
end LiebFiniteSpinSewing
