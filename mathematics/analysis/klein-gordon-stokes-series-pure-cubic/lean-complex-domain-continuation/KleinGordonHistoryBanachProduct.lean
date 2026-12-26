import KleinGordonGlobalRayIntegrability

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

abbrev HistorySpace (a : ℝ) := RayFunctions 0 a

noncomputable def segmentCutoff (a : ℝ) (ha : 0≤a) (u : HistorySpace a) : ℝ→Wiener :=
  (Icc 0 a).indicator (fun t=>u (clampInterval 0 a ha t))

theorem segmentCutoff_val (a : ℝ) (ha : 0≤a) (u : HistorySpace a) (t : Icc 0 a) :
    segmentCutoff a ha u t=u t := by
  rw [segmentCutoff,indicator_of_mem t.2,clampInterval_of_mem 0 a ha t t.2]

theorem segmentCutoff_causal (a : ℝ) (ha : 0≤a) (u : HistorySpace a) : Causal (segmentCutoff a ha u) := by
  intro t ht
  rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_lt_of_ge h.1 ht)]

theorem segmentCutoff_bound (a : ℝ) (ha : 0≤a) (u : HistorySpace a) (t : ℝ) :
    ‖segmentCutoff a ha u t‖≤‖u‖ := by
  by_cases ht : t∈Icc 0 a
  · rw [segmentCutoff,indicator_of_mem ht]
    exact u.norm_coe_le_norm _
  · rw [segmentCutoff,indicator_of_notMem ht,norm_zero]
    exact norm_nonneg _

theorem segmentCutoff_BI (a : ℝ) (ha : 0≤a) (u : HistorySpace a) :
    BoundedIntegrable (segmentCutoff a ha u) := by
  have h : Continuous (fun t=>u (clampInterval 0 a ha t)) := u.continuous.comp (clampInterval_continuous 0 a ha)
  exact ⟨(integrable_indicator_iff measurableSet_Icc).2 h.integrableOn_Icc,‖u‖,norm_nonneg _,segmentCutoff_bound a ha u⟩

theorem segmentCutoff_regular (a : ℝ) (ha : 0≤a) (u : HistorySpace a) (x : ℝ)
    (hx0 : x≠0) (hxa : x≠a) : ContinuousAt (segmentCutoff a ha u) x := by
  have hc : Continuous (fun t=>u (clampInterval 0 a ha t)) := u.continuous.comp (clampInterval_continuous 0 a ha)
  by_cases hx : x<0
  · apply (continuousAt_const (y:=(0:Wiener))).congr
    filter_upwards [isOpen_Iio.eventually_mem (show x∈Iio 0 from hx)] with t ht
    rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_lt_of_ge h.1 ht)]
  · by_cases hx' : a<x
    · apply (continuousAt_const (y:=(0:Wiener))).congr
      filter_upwards [isOpen_Ioi.eventually_mem (show x∈Ioi a from hx')] with t ht
      rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_le_of_gt ht h.2)]
    · have hm : x∈Ioo 0 a := ⟨lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0),lt_of_le_of_ne (le_of_not_gt hx') hxa⟩
      apply hc.continuousAt.congr
      filter_upwards [isOpen_Ioo.eventually_mem hm] with t ht
      rw [segmentCutoff,indicator_of_mem (show t∈Icc 0 a from Ioo_subset_Icc_self ht)]

theorem segmentCutoff_add (a : ℝ) (ha : 0≤a) (u v : HistorySpace a) :
    segmentCutoff a ha (u+v)=segmentCutoff a ha u+segmentCutoff a ha v := by
  funext t
  by_cases ht : t∈Icc 0 a
  · simp [segmentCutoff,indicator_of_mem ht]
  · simp [segmentCutoff,indicator_of_notMem ht]

theorem segmentCutoff_smul (a : ℝ) (ha : 0≤a) (z : ℂ) (u : HistorySpace a) :
    segmentCutoff a ha (z • u)=z • segmentCutoff a ha u := by
  funext t
  by_cases ht : t∈Icc 0 a
  · simp [segmentCutoff,indicator_of_mem ht]
  · simp [segmentCutoff,indicator_of_notMem ht]

/-- Actual causal product of two possibly different compact history
segments, viewed as a continuous function of time on a third segment.
The endpoint cutoffs may jump. -/
noncomputable def historyProduct (a b T : ℝ) (ha : 0≤a) (hb : 0≤b)
    (u : HistorySpace a) (v : HistorySpace b) : HistorySpace T :=
  ⟨fun t=>rayConv (segmentCutoff a ha u) (segmentCutoff b hb v) t,
    (rayConv_continuous_of_two_cutoffs _ _ (segmentCutoff_BI a ha u) (segmentCutoff_BI b hb v) b
      (segmentCutoff_regular b hb v)).comp continuous_subtype_val⟩

theorem historyProduct_apply (a b T : ℝ) (ha : 0≤a) (hb : 0≤b)
    (u : HistorySpace a) (v : HistorySpace b) (t : Icc 0 T) :
    historyProduct a b T ha hb u v t=rayConv (segmentCutoff a ha u) (segmentCutoff b hb v) t := rfl

theorem historyProduct_bound (a b T : ℝ) (ha : 0≤a) (hb : 0≤b) (hT : 0≤T)
    (u : HistorySpace a) (v : HistorySpace b) :
    ‖historyProduct a b T ha hb u v‖≤T*‖u‖*‖v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  rw [historyProduct_apply,rayConv_interval _ _ (segmentCutoff_causal a ha u) (segmentCutoff_causal b hb v) t t.2.1]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (C:=‖u‖*‖v‖) (f:=fun s=>wienerConvolution (segmentCutoff a ha u s) (segmentCutoff b hb v (t-s)))
    (fun s _=>(wienerConvolution_norm_le _ _).trans (mul_le_mul (segmentCutoff_bound a ha u s)
      (segmentCutoff_bound b hb v (t-s)) (norm_nonneg _) (norm_nonneg _)))
  rw [sub_zero,abs_of_nonneg t.2.1] at h
  refine h.trans ?_
  calc
    ‖u‖*‖v‖*(t:ℝ) ≤ ‖u‖*‖v‖*T := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
    _ = T*‖u‖*‖v‖ := by ring

/-- Continuous bilinear map on the actual compact-history Banach spaces.
This is the genuine cutoff-convolution operation used by the nonlinear
Volterra source. -/
noncomputable def historyProductCLM (a b T : ℝ) (ha : 0≤a) (hb : 0≤b) (hT : 0≤T) :
    HistorySpace a→L[ℂ] HistorySpace b→L[ℂ] HistorySpace T :=
  LinearMap.mkContinuous₂
    { toFun := fun u=> {
        toFun := historyProduct a b T ha hb u
        map_add' := fun v w=>by
          apply ContinuousMap.ext
          intro t
          simp only [historyProduct_apply,ContinuousMap.add_apply,segmentCutoff_add]
          rw [rayConv_add_right _ _ _ (segmentCutoff_BI a ha u) (segmentCutoff_BI b hb v) (segmentCutoff_BI b hb w)]
          rfl
        map_smul' := fun z v=>by
          apply ContinuousMap.ext
          intro t
          simp only [historyProduct_apply,ContinuousMap.smul_apply,segmentCutoff_smul]
          rw [rayConv_smul_right]
          rfl }
      map_add' := fun u w=>by
        apply LinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro t
        change rayConv (segmentCutoff a ha (u+w)) (segmentCutoff b hb v) t=
          rayConv (segmentCutoff a ha u) (segmentCutoff b hb v) t+rayConv (segmentCutoff a ha w) (segmentCutoff b hb v) t
        rw [segmentCutoff_add,rayConv_comm (segmentCutoff a ha u+segmentCutoff a ha w),
          rayConv_add_right _ _ _ (segmentCutoff_BI b hb v) (segmentCutoff_BI a ha u) (segmentCutoff_BI a ha w),
          rayConv_comm (segmentCutoff b hb v) (segmentCutoff a ha u),rayConv_comm (segmentCutoff b hb v) (segmentCutoff a ha w)]
        rfl
      map_smul' := fun z u=>by
        apply LinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro t
        change rayConv (segmentCutoff a ha (z • u)) (segmentCutoff b hb v) t=z • rayConv (segmentCutoff a ha u) (segmentCutoff b hb v) t
        rw [segmentCutoff_smul,rayConv_comm (z • segmentCutoff a ha u),rayConv_smul_right,rayConv_comm (segmentCutoff b hb v) (segmentCutoff a ha u)]
        rfl } T (historyProduct_bound a b T ha hb hT)

theorem historyProductCLM_apply (a b T : ℝ) (ha : 0≤a) (hb : 0≤b) (hT : 0≤T)
    (u : HistorySpace a) (v : HistorySpace b) : historyProductCLM a b T ha hb hT u v=historyProduct a b T ha hb u v := rfl

end KGActual
#print axioms KGActual.historyProduct_bound
#print axioms KGActual.historyProductCLM_apply
