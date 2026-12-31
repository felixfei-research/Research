import BaurGeneralDiskThreshold

/-! Smooth division through the regular affine node without any
global compact-support hypothesis on the analytic regular radial
eigenfunctions. Local compact parameter control justifies the
genuine differentiated integral and its continuity. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped Topology
namespace BaurAnnulus

theorem actual_regular_segment_bounds (c q t:ℝ) (ht:t∈Icc 0 1):
    c+t*(q-c)∈Icc (min c q) (max c q):=by
  rcases le_total c q with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h)]

theorem actual_regular_segment_local_bounds (c x q t:ℝ) (hq:q∈Metric.ball x (1:ℝ)) (ht:t∈Icc 0 1):
    c+t*(q-c)∈Icc (min c (x-1)) (max c (x+1)):=by
  have hq':|q-x|<1:=by simpa [Metric.mem_ball,Real.dist_eq] using hq
  have hqL:x-1≤q:=by linarith [(abs_lt.mp hq').1]
  have hqR:q≤x+1:=by linarith [(abs_lt.mp hq').2]
  have h:=actual_regular_segment_bounds c q t ht
  exact ⟨(min_le_min_left c hqL).trans h.1,h.2.trans (max_le_max_left c hqR)⟩

theorem actual_regular_node_factor_local_deriv_bound (c x:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v):
    ∃ K:ℝ,0≤K∧∀ q∈Metric.ball x (1:ℝ),∀ t∈Icc 0 1,
      ‖t*deriv (deriv v) (c+t*(q-c))‖≤K:=by
  have hv₁:ContDiff ℝ 1 (deriv v):=(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) v from hv)).2.2
  have hd₂:=hv₁.continuous_deriv le_rfl
  obtain ⟨K,hK⟩:BddAbove ((fun y=>‖deriv (deriv v) y‖)'' Icc (min c (x-1)) (max c (x+1))):=
    isCompact_Icc.bddAbove_image hd₂.continuousOn.norm
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro q hq t ht
  have hb:‖deriv (deriv v) (c+t*(q-c))‖≤K:=
    hK ⟨_,actual_regular_segment_local_bounds c x q t hq ht,rfl⟩
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hb.trans (le_max_left K 0))

theorem actual_regular_node_factor_deriv (c:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v) (x:ℝ):
    HasDerivAt (actualDiskNodeFactor c v) (actualDiskNodeFactorD c v x) x:=by
  have hv₁:ContDiff ℝ 1 (deriv v):=(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) v from hv)).2.2
  have hd₂:=hv₁.continuous_deriv le_rfl
  obtain ⟨K,hK,hbound⟩:=actual_regular_node_factor_local_deriv_bound c x v hv
  let μ:Measure ℝ:=volume.restrict (Icc (0:ℝ) 1)
  let F(q t:ℝ):ℝ:=deriv v (c+t*(q-c))
  let D(q t:ℝ):ℝ:=t*deriv (deriv v) (c+t*(q-c))
  have hF(q:ℝ):Continuous (F q):=(hv.continuous_deriv (by norm_num)).comp (by fun_prop)
  have hD(q:ℝ):Continuous (D q):=continuous_id.mul (hd₂.comp (by fun_prop))
  have hFint:Integrable (F x) μ:=(hF x).continuousOn.integrableOn_Icc
  have hKint:Integrable (fun _ : ℝ=>K) μ:=continuousOn_const.integrableOn_Icc
  have hderiv(t q:ℝ):HasDerivAt (fun q=>F q t) (D q t) q:=by
    have hi:HasDerivAt (fun q:ℝ=>c+t*(q-c)) t q:=by
      simpa using (((hasDerivAt_id q).sub_const c).const_mul t).const_add c
    have hh:=((hv₁.differentiable le_rfl) (c+t*(q-c))).hasDerivAt.comp q hi
    unfold F D
    convert hh using 1
    ring
  have hb:∀ᵐ t ∂μ,∀ q∈Metric.ball x (1:ℝ),‖D q t‖≤K:=by
    filter_upwards [ae_restrict_mem (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) 1))] with t ht
    exact fun q hq=>hbound q hq t ht
  have hDiff:∀ᵐ t ∂μ,∀ q∈Metric.ball x (1:ℝ),HasDerivAt (fun q=>F q t) (D q t) q:=
    ae_of_all _ (fun t q _=>hderiv t q)
  have hfmeas:∀ᶠ q in 𝓝 x,AEStronglyMeasurable (F q) μ:=Eventually.of_forall fun q=>(hF q).aestronglyMeasurable
  have hInt:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun _=>K)
    (by norm_num:0<(1:ℝ)) hfmeas hFint (hD x).aestronglyMeasurable hb hKint hDiff
  exact hInt.2.const_mul (-c)

theorem actual_regular_node_factorD_continuous (c:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v):
    Continuous (actualDiskNodeFactorD c v):=by
  have hv₁:ContDiff ℝ 1 (deriv v):=(contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) v from hv)).2.2
  have hd₂:=hv₁.continuous_deriv le_rfl
  let μ:Measure ℝ:=volume.restrict (Icc (0:ℝ) 1)
  let D(q t:ℝ):ℝ:=t*deriv (deriv v) (c+t*(q-c))
  have hD(q:ℝ):Continuous (D q):=continuous_id.mul (hd₂.comp (by fun_prop))
  have hc:Continuous (fun q:ℝ=>∫ t,D q t ∂μ):=by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨K,hK,hb⟩:=actual_regular_node_factor_local_deriv_bound c q v hv
    have hKint:Integrable (fun _ : ℝ=>K) μ:=continuousOn_const.integrableOn_Icc
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ=>K)
    · exact Eventually.of_forall fun x=>(hD x).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds q (by norm_num:0<(1:ℝ))] with x hx
      filter_upwards [ae_restrict_mem (measurableSet_Icc:MeasurableSet (Icc (0:ℝ) 1))] with t ht
      exact hb x hx t ht
    · exact hKint
    · apply ae_of_all _
      intro t
      exact (continuous_const.mul (hd₂.comp (show Continuous (fun q:ℝ=>c+t*(q-c)) by fun_prop))).continuousAt
  exact continuous_const.mul hc

theorem actual_regular_node_factor_continuous (c:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v):
    Continuous (actualDiskNodeFactor c v):=
  continuous_iff_continuousAt.mpr fun x=>(actual_regular_node_factor_deriv c v hv x).continuousAt

#print axioms BaurAnnulus.actual_regular_segment_bounds
#print axioms BaurAnnulus.actual_regular_segment_local_bounds
#print axioms BaurAnnulus.actual_regular_node_factor_local_deriv_bound
#print axioms BaurAnnulus.actual_regular_node_factor_deriv
#print axioms BaurAnnulus.actual_regular_node_factorD_continuous
#print axioms BaurAnnulus.actual_regular_node_factor_continuous
end BaurAnnulus
