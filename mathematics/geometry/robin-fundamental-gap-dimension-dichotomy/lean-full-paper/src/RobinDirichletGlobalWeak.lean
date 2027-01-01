import RobinH1GreenClosed
import RobinLocalWeakMollification
import RobinZeroExtend
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 900000
theorem dirichlet_zero_global_weak (K : CenteredRegion dim) (hd : 0<dim) (u : H1 K.region)
    (hT : H1Trace K u=0) (i : Fin dim) :
    RobinWeakPartial dim univ (K.region.carrier.indicator (H1Mass K.region u))
      (K.region.carrier.indicator (partialMap K.region.carrier i u.val)) i := by
  intro φ hf hC hD
  rw [Measure.restrict_univ,robin_indicator_pair dim _ K.region.open_carrier.measurableSet,
    robin_indicator_pair dim _ K.region.open_carrier.measurableSet]
  exact zero_trace_green K hd i u hT hf hC
theorem dirichlet_global_mollify_partial (K : CenteredRegion dim) (hd : 0<dim) (u : H1 K.region)
    (hT : H1Trace K u=0) (i : Fin dim) {ε : ℝ} (hε : 0<ε) (z : Point dim) :
    bulkPartial i (robinMollFun K.region ε hε (H1Mass K.region u)) z=
      robinMollFun K.region ε hε (partialMap K.region.carrier i u.val) z := by
  have hf := (memLp_indicator_iff_restrict K.region.open_carrier.measurableSet).2 (Lp.memLp (H1Mass K.region u))
  have hg := (memLp_indicator_iff_restrict K.region.open_carrier.measurableSet).2 (Lp.memLp (partialMap K.region.carrier i u.val))
  have H := robin_local_mollify_derivative dim (D:=univ) isOpen_univ
    (by simpa using hf) (by simpa using hg) i (dirichlet_zero_global_weak K hd u hT i) ε hε (subset_univ (closedBall z ε))
  simpa [robinMollFun] using H
theorem robin_mollFun_support_near (K : Region dim) {ε : ℝ} (hε : 0<ε) (u : BulkL2 K.carrier) :
    tsupport (robinMollFun K ε hε u)⊆cthickening ε (closure K.carrier) := by
  apply closure_minimal _ isClosed_cthickening
  intro z hz
  by_contra H
  have Hzero : robinMollFun K ε hε u z=0 := by
    unfold robinMollFun
    rw [robin_mollify_reverse dim]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    by_cases hy:y∈K.carrier
    · have hk : robinMollKernel dim ε hε (z-y)=0 := by
        by_contra hk
        have hb:=robin_moll_kernel_support dim ε hε (show z-y∈Function.support (robinMollKernel dim ε hε) from hk)
        rw [mem_ball,dist_zero_right,←dist_eq_norm] at hb
        exact H ((closedBall_subset_cthickening (subset_closure hy) ε) (by exact hb.le))
      simp [hk]
    · simp [hy]
  exact hz Hzero
#print axioms dirichlet_zero_global_weak
#print axioms dirichlet_global_mollify_partial
#print axioms robin_mollFun_support_near
end RobinFull
