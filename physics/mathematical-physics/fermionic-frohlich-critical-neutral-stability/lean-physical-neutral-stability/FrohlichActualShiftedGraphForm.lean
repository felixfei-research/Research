import FrohlichActualFreeFockEmbedding
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

/-- The shifted literal interaction form on the actual complete free
graph Hilbert carrier, not a scalar standing for an unspecified form. -/
def actualShiftedFockQ {q:ℕ}(α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):ℝ:=
  physicalClosedShiftedForm (actualFreeFockRead x) (actual_free_fock_read_domain x) α hα

theorem actual_shifted_fock_Q_bounds {q:ℕ}(α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):
    (1/2:ℝ)*‖x‖^2≤actualShiftedFockQ α hα x∧
      actualShiftedFockQ α hα x≤physicalFormBoundConstant ι α*‖x‖^2:=by
  unfold actualShiftedFockQ
  rw [actual_free_fock_graph_normSq x]
  exact physical_closed_shifted_norm_equivalence (actualFreeFockRead x) (actual_free_fock_read_domain x) α hα

theorem actual_shifted_fock_Q_zero {q:ℕ}(α:ℝ)(hα:0≤α):
    actualShiftedFockQ α hα (0:ActualFreeFockGraph ι q)=0:=by
  have H:=actual_shifted_fock_Q_bounds α hα (0:ActualFreeFockGraph ι q)
  simp only [norm_zero,zero_pow (by norm_num:2≠0),mul_zero] at H
  exact le_antisymm H.2 H.1

def actualFreeFockTrunc {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):ActualFreeFockGraph ι q:=
  actualFreeFockEncode (physicalFockTruncatedGraph K F) (physical_truncated_graph_in_domain K F)

theorem actual_free_fock_trunc_read {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    actualFreeFockRead (actualFreeFockTrunc K F)=physicalFockTruncatedGraph K F:=
  actual_free_fock_read_encode _ _

theorem physical_closed_shifted_congr {q:ℕ}{g h:∀n,PhysicalSectorGraph ι q n}
    (e:g=h)(hg:g∈physicalFockFormDomain ι q)(hh:h∈physicalFockFormDomain ι q)
    (α:ℝ)(hα:0≤α):
    physicalClosedShiftedForm g hg α hα=physicalClosedShiftedForm h hh α hα:=by
  subst h
  rfl

theorem actual_shifted_fock_Q_core {q:ℕ}(α:ℝ)(hα:0≤α)(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    actualShiftedFockQ α hα (actualFreeFockTrunc K F)=truncatedShiftedForm K F α:=by
  unfold actualShiftedFockQ
  exact (physical_closed_shifted_congr (actual_free_fock_trunc_read K F) _ (physical_truncated_graph_in_domain K F) α hα).trans
    (physical_closed_shifted_agrees_core K F α hα)

theorem actual_free_fock_read_sub {q:ℕ}(x y:ActualFreeFockGraph ι q):
    actualFreeFockRead (x-y)=actualFreeFockRead x-actualFreeFockRead y:=by
  rw [sub_eq_add_neg,show -y=(-1:ℂ)•y by rw [neg_one_smul],
    actual_free_fock_read_add,actual_free_fock_read_smul,neg_one_smul,sub_eq_add_neg]

theorem actual_free_fock_trunc_approx_tendsto {q:ℕ}(x:ActualFreeFockGraph ι q)
    (A:PhysicalGraphApproximation (actualFreeFockRead x)):
    Tendsto (fun m=>actualFreeFockTrunc (A.cutoff m) (A.tests m)) atTop (𝓝 x):=by
  rw [Metric.tendsto_atTop]
  intro ε he
  have ht:Tendsto physicalApproxTolerance atTop (𝓝 0):=physical_approx_tolerance_tendsto
  -- eventual uniform rather than a solitary approximation
  have hE:=ht.eventually (gt_mem_nhds (sq_pos_of_pos he))
  rw [eventually_atTop] at hE
  obtain ⟨M,hM⟩:=hE
  refine ⟨M,fun k hk=>?_⟩
  rw [dist_eq_norm]
  have H:‖actualFreeFockTrunc (A.cutoff k) (A.tests k)-x‖^2≤physicalApproxTolerance k:=by
    rw [actual_free_fock_graph_normSq,actual_free_fock_read_sub,actual_free_fock_trunc_read]
    exact A.error_le k
  exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp (H.trans_lt (hM k hk))

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_shifted_fock_Q_bounds
#print axioms NeutralFrohlichFock.actual_shifted_fock_Q_core
#print axioms NeutralFrohlichFock.actual_free_fock_trunc_approx_tendsto
