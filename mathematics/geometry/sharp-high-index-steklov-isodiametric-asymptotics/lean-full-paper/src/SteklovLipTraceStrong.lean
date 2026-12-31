import SteklovLipMollifyTrace
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff
namespace SharpSteklov
set_option maxHeartbeats 2000000
theorem steklov_frontier_subset (K : DiameterAlignedBody) : frontier K.carrier⊆K.carrier := by
  simpa only [K.compact.isClosed.closure_eq] using (frontier_subset_closure (s:=K.carrier))
theorem steklov_trace_local_mollify_strong (K : DiameterAlignedBody) (c : Plane) (s ε : ℝ) (hε : 0<ε)
    (hMargin : ∀ z∈K.carrier,closedBall (steklovDilation c s z) ε⊆interior K.carrier)
    {f : Plane→ℝ} (hf : Continuous f) {L : ℝ≥0} (hl : LipschitzOnWith L f K.carrier) :
    Tendsto (fun n=>(steklov_trace_cont_memLp K
      ((steklov_local_mollify_smooth K ε hε n (steklov_bulk_cont_memLp K hf)).continuous.comp
        (steklov_dilation_continuous c s))).toLp (steklovLocalMollify K ε hε n f ∘ steklovDilation c s)) atTop
      (𝓝 ((steklov_trace_cont_memLp K (hf.comp (steklov_dilation_continuous c s))).toLp (f ∘ steklovDilation c s))) := by
  let F n:=steklovLocalMollify K ε hε n f ∘ steklovDilation c s
  let G:=f ∘ steklovDilation c s
  have hF n:Continuous (F n):=(steklov_local_mollify_smooth K ε hε n (steklov_bulk_cont_memLp K hf)).continuous.comp
      (steklov_dilation_continuous c s)
  have hG : Continuous G:=hf.comp (steklov_dilation_continuous c s)
  let C:=Real.sqrt ((steklovBoundaryVolume K) univ).toReal
  have H (n : ℕ) : ‖(steklov_trace_cont_memLp K (hF n)).toLp (F n)-
       (steklov_trace_cont_memLp K hG).toLp G‖≤(L:ℝ)*steklovMollRadius ε n*C := by
    rw [←MemLp.toLp_sub]
    apply steklov_traceLp_norm_of_bound K _ (by have := steklov_moll_radius_pos hε n; positivity)
    filter_upwards [ae_restrict_mem (μ:=Measure.hausdorffMeasure (X:=Plane) 1) isClosed_frontier.measurableSet] with z hz
    have hball := (closedBall_subset_closedBall (steklov_moll_radius_le hε n)).trans (hMargin z (steklov_frontier_subset K hz))
    have H := steklov_lip_local_mollify_gap K (steklov_moll_radius_pos hε n) hball hf hl
    change ‖F n z-G z‖≤_
    rw [norm_sub_rev]
    exact H
  apply Metric.tendsto_atTop.mpr
  intro η hη
  have ht := ((steklov_moll_radius_tendsto ε).const_mul (L:ℝ)).mul_const C
  simp only [mul_zero,zero_mul] at ht
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp ht η hη
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_eq_norm]
  apply (H n).trans_lt
  have h:=hN n hn
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by have := steklov_moll_radius_pos hε n; positivity)] at h

theorem steklov_trace_dilation_strong (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {f : Plane→ℝ} (hf : Continuous f) {L : ℝ≥0} (hl : LipschitzOnWith L f K.carrier) :
    Tendsto (fun n=>(steklov_trace_cont_memLp K (hf.comp (steklov_dilation_continuous c (steklovScale n)))).toLp
      (f ∘ steklovDilation c (steklovScale n))) atTop (𝓝 ((steklov_trace_cont_memLp K hf).toLp f)) := by
  let C:=Real.sqrt ((steklovBoundaryVolume K) univ).toReal
  have H (n : ℕ) : ‖(steklov_trace_cont_memLp K (hf.comp (steklov_dilation_continuous c (steklovScale n)))).toLp
      (f ∘ steklovDilation c (steklovScale n))-(steklov_trace_cont_memLp K hf).toLp f‖
        ≤(L:ℝ)*(1-steklovScale n)*C := by
    rw [←MemLp.toLp_sub]
    apply steklov_traceLp_norm_of_bound K _ (by exact mul_nonneg L.coe_nonneg (sub_nonneg.mpr (steklov_scale_lt_one n).le))
    filter_upwards [ae_restrict_mem (μ:=Measure.hausdorffMeasure (X:=Plane) 1) isClosed_frontier.measurableSet] with z hz
    have hzK := steklov_frontier_subset K hz
    have hT := interior_subset (steklov_dilation_inward K hc (steklov_scale_pos n).le (steklov_scale_lt_one n)
      (mem_image_of_mem _ hzK))
    have ht := hl.dist_le_mul (steklovDilation c (steklovScale n) z) hT z hzK
    rw [dist_eq_norm,dist_eq_norm] at ht
    apply ht.trans
    gcongr
    have he : steklovDilation c (steklovScale n) z-z=(steklovScale n-1) • (z-c) := by unfold steklovDilation; rw [sub_smul,one_smul];abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (steklov_scale_lt_one n).le),←dist_eq_norm]
    have H := K.diam_dist_bound hzK (interior_subset hc)
    nlinarith [mul_le_mul_of_nonneg_left H (by linarith [steklov_scale_lt_one n] : 0≤1-steklovScale n)]
  apply Metric.tendsto_atTop.mpr
  intro η hη
  have ht := (((tendsto_const_nhds (x:=(1:ℝ))).sub steklov_scale_tendsto).const_mul (L:ℝ)).mul_const C
  simp only [sub_self,mul_zero,zero_mul] at ht
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp ht η hη
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_eq_norm]
  apply (H n).trans_lt
  have h:=hN n hn
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by exact mul_nonneg (mul_nonneg L.coe_nonneg (sub_nonneg.mpr (steklov_scale_lt_one n).le)) (Real.sqrt_nonneg _))] at h
#print axioms steklov_trace_local_mollify_strong
#print axioms steklov_trace_dilation_strong
end SharpSteklov
