import ScottUncutGraphForce

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem actual_l1_convergence_in_measure (F:Space→V)(seq:ℕ→Space→V)
    (hF:Integrable F)(hs:∀ n,Integrable (seq n))
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-F x‖) atTop (𝓝 0)):
    TendstoInMeasure volume seq atTop F:=by
  have h1:MemLp F 1 volume:=memLp_one_iff_integrable.mpr hF
  have h2 (n:ℕ):MemLp (seq n) 1 volume:=memLp_one_iff_integrable.mpr (hs n)
  have hL:Tendsto (fun n=>(h2 n).toLp (seq n)) atTop (𝓝 (h1.toLp F)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hErr.congr ?_
    intro n
    rw [←MemLp.toLp_sub,Lp.norm_toLp,eLpNorm_one_eq_lintegral_enorm]
    exact integral_norm_eq_lintegral_enorm ((h2 n).sub h1).1
  exact (tendstoInMeasure_of_tendsto_Lp hL).congr (fun n=>(h2 n).coeFn_toLp) h1.coeFn_toLp

theorem actual_l2_convergence_in_measure (F:Space→V)(seq:ℕ→Space→V)
    (hF:MemLp F 2 volume)(hs:∀ n,MemLp (seq n) 2 volume)
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-F x‖^2) atTop (𝓝 0)):
    TendstoInMeasure volume seq atTop F:=
  (tendstoInMeasure_of_tendsto_Lp (actual_real_l2_convergence F seq hF hs hErr)).congr
    (fun n=>(hs n).coeFn_toLp) hF.coeFn_toLp

theorem smooth_tag_negLap_integrable (F:Space→V)(hF:ContDiff ℝ 2 F)(hS:HasCompactSupport F):
    Integrable (realNegLap F) :=by
  unfold realNegLap
  apply Integrable.neg
  apply integrable_finset_sum
  intro i _
  have hD:=smooth_realDirDeriv_contDiff F hF (tagBasis i)
  have hDS:=smooth_realDirDeriv_support F hS (tagBasis i)
  exact ((hD.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (smooth_realDirDeriv_support _ hDS (tagBasis i))

/-- The L¹ tag-Laplacian limit used by Fourier inversion is the same
physical representative as the L² graph limit. Thus the local equation
and force construction need not assume the equality of the two limits. -/
theorem actual_graph_l1_l2_laplacian_identification (G T S:Space→V)
    (seq:ℕ→Space→V)(h:TagGraphApprox G T seq)(hS:Integrable S)
    (hErr:Tendsto (fun n=>∫ x:Space,‖realNegLap (seq n) x-S x‖) atTop (𝓝 0)):
    T=ᵐ[volume] S :=
  tendstoInMeasure_ae_unique (actual_l2_convergence_in_measure T _ h.hT h.memT h.errT)
    (actual_l1_convergence_in_measure S _ hS (fun n=>smooth_tag_negLap_integrable _ (h.smooth n).1 (h.smooth n).2) hErr)

theorem actual_graph_congr_laplacian (G T S:Space→V)(seq:ℕ→Space→V)
    (h:TagGraphApprox G T seq)(hEq:T=ᵐ[volume] S):
    TagGraphApprox G S seq :=by
  refine ⟨h.hU,(memLp_congr_ae hEq).mp h.hT,h.smooth,h.mem,h.memT,h.err,?_⟩
  refine h.errT.congr ?_
  intro n
  apply integral_congr_ae
  filter_upwards [hEq] with x hx
  rw [hx]

end
end ScottFourier
#print axioms ScottFourier.actual_graph_l1_l2_laplacian_identification
#print axioms ScottFourier.actual_graph_congr_laplacian
