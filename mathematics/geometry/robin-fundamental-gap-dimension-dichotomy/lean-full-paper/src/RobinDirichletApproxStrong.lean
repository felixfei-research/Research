import RobinDirichletSmoothApproxData
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem dirichlet_approx_L2 (K : CenteredRegion dim) (A : DirichletApproxData K)
    (u : BulkL2 K.region.carrier) :
    Tendsto (fun n=>(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet
      (dirichlet_approx_smooth K A u n).continuous).toLp (dirichletApproxFun K A u n)) atTop (𝓝 u) := by
  let U:=zeroExtendLp K.region u
  let f:=K.region.carrier.indicator u
  have hf : MemLp f 2 volume:=robin_indicator_memLp K.region (Lp.memLp u)
  let g (n : ℕ):=robinMollFun K.region (robinMollRadius 1 n) (robin_moll_radius_pos (by norm_num) n) u
  let hg (n : ℕ) : MemLp (g n) 2 volume:=robin_mollify_memLp dim _ _ _ hf
  let G (n : ℕ):=(hg n).toLp (g n)
  have hG : Tendsto G atTop (𝓝 U):=robin_mollify_strong dim 1 (by norm_num) f hf
  have hidx : Tendsto A.m atTop atTop:=tendsto_atTop_mono A.ge tendsto_id
  let T (n : ℕ):=globalDilationLp K.center (dirichletScale n) (dirichlet_scale_pos n)
  have hT : Tendsto (fun n=>T n U) atTop (𝓝 U):=
    global_dilation_strong K.center dirichlet_scale_pos dirichlet_scale_ge_one dirichlet_scale_tendsto U
  have hGU : Tendsto (fun n=>T n (G (A.m n))) atTop (𝓝 U) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h0:=tendsto_iff_norm_sub_tendsto_zero.mp (hG.comp hidx)
    have h1:=tendsto_iff_norm_sub_tendsto_zero.mp hT
    have H:=h0.add h1
    rw [zero_add] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>norm_nonneg _)
    intro n
    have hD : ‖T n (G (A.m n))-T n U‖≤‖G (A.m n)-U‖ := by
      rw [←global_dilation_sub]
      exact global_dilation_contract _ _ _ (dirichlet_scale_ge_one n) _
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_right hD _)
  have H:= (robinBulkRestrict K.region).continuous.continuousAt.tendsto.comp hGU
  have hU : robinBulkRestrict K.region U=u := by
    exact (robin_indicator_restrict_actual K.region (Lp.memLp u)).trans (Lp.toLp_coeFn u _)
  rw [hU] at H
  apply H.congr'
  filter_upwards with n
  apply Lp.ext
  have hAE := global_dilation_ae K.center (dirichletScale n) (dirichlet_scale_pos n) (G (A.m n))
  have hAE' := (global_dilation_qmp K.center (dirichletScale n) (dirichlet_scale_pos n)).ae_eq_comp ((hg (A.m n)).coeFn_toLp)
  have hrestr := endo_Lp_restrict_coe (μ:=volume) (ν:=BulkMeasure K.region.carrier) Measure.restrict_le_self (T n (G (A.m n)))
  filter_upwards [hrestr,ae_restrict_of_ae (s:=K.region.carrier) hAE,ae_restrict_of_ae (s:=K.region.carrier) hAE',
    (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet
      (dirichlet_approx_smooth K A u n).continuous).coeFn_toLp] with z h1 h2 h3 h4
  change robinBulkRestrict K.region (T n (G (A.m n))) z=_ at h1
  change robinBulkRestrict K.region (T n (G (A.m n))) z=_
  rw [h1,h4]
  exact h2.trans h3
#print axioms dirichlet_approx_L2
end RobinFull
