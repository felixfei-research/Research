import FrohlichActualShiftedPhaseCore
import FrohlichActualShiftedGraphQuadratic
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

theorem actual_free_fock_trunc_scale {q:ℕ}(K:ℕ)(F:∀n,PhysicalSectorTest ι q n)(c:ℂ):
    actualFreeFockTrunc K (fun n=>complexPhysicalScaleTest c (F n))=c•actualFreeFockTrunc K F:=by
  apply actual_free_fock_read_injective
  rw [actual_free_fock_read_smul,actual_free_fock_trunc_read,actual_free_fock_trunc_read]
  funext n
  by_cases hn:n<K
  · simp only [physicalFockTruncatedGraph,if_pos hn,Pi.smul_apply]
    exact complex_physical_scale_graph c (F n)
  · simp [physicalFockTruncatedGraph,hn]

theorem actual_truncated_test_phase {q:ℕ}(K:ℕ)(F:∀n,PhysicalSectorTest ι q n)(α:ℝ):
    truncatedShiftedForm K (fun n=>complexPhysicalScaleTest Complex.I (F n)) α=truncatedShiftedForm K F α:=by
  unfold truncatedShiftedForm
  refine (shifted_test_form_eq_of_values K _ (fun n=>complexPhysicalScaleTest Complex.I (truncatePhysicalSectorTest K F n)) α ?_).trans
    (actual_shifted_test_phase K (truncatePhysicalSectorTest K F) α)
  intro n p
  unfold truncatePhysicalSectorTest
  split_ifs with hn
  · simp [if_pos hn]
  · simp [complexPhysicalScaleTest,zeroPhysicalSectorTest,if_neg hn]

theorem actual_shifted_Q_phase {q:ℕ}(α:ℝ)(hα:0≤α)(x:ActualFreeFockGraph ι q):
    actualShiftedFockQ α hα (Complex.I•x)=actualShiftedFockQ α hα x:=by
  let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
  let X:=fun m=>actualFreeFockTrunc (A.cutoff m) (A.tests m)
  have hX:Tendsto X atTop (𝓝 x):=actual_free_fock_trunc_approx_tendsto x A
  let Q:=fun z:ActualFreeFockGraph ι q=>actualShiftedFockQ α hα z
  have hC:Continuous Q:=actual_shifted_fock_Q_continuous α hα
  have H1:Tendsto (fun m=>Q (Complex.I•X m)) atTop (𝓝 (Q (Complex.I•x))):=(hC.tendsto _).comp (hX.const_smul Complex.I)
  have H2:Tendsto (fun m=>Q (X m)) atTop (𝓝 (Q x)):=(hC.tendsto _).comp hX
  apply tendsto_nhds_unique H1
  apply H2.congr
  intro m
  change Q (X m)=Q (Complex.I•X m)
  unfold Q X
  rw [←actual_free_fock_trunc_scale,actual_shifted_fock_Q_core,actual_shifted_fock_Q_core]
  exact (actual_truncated_test_phase (A.cutoff m) (A.tests m) α).symm

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_shifted_Q_phase
