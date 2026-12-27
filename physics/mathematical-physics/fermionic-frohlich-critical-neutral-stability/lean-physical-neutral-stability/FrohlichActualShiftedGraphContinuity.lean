import FrohlichActualShiftedGraphForm
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

theorem actual_shifted_fock_Q_difference {q:ℕ}(α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q):
    |actualShiftedFockQ α hα x-actualShiftedFockQ α hα y|≤
      Real.sqrt (physicalFormBoundConstant ι α*‖x-y‖^2)*
      Real.sqrt (2*physicalFormBoundConstant ι α*(‖x‖^2+‖y‖^2)):=by
  let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
  let B:=canonicalPhysicalGraphApproximation (actualFreeFockRead y) (actual_free_fock_read_domain y)
  let X:=fun m=>actualFreeFockTrunc (A.cutoff m) (A.tests m)
  let Y:=fun m=>actualFreeFockTrunc (B.cutoff m) (B.tests m)
  let C:=physicalFormBoundConstant ι α
  have hX:Tendsto X atTop (𝓝 x):=actual_free_fock_trunc_approx_tendsto x A
  have hY:Tendsto Y atTop (𝓝 y):=actual_free_fock_trunc_approx_tendsto y B
  have hQX:Tendsto (fun m=>truncatedShiftedForm (A.cutoff m) (A.tests m) α) atTop (𝓝 (actualShiftedFockQ α hα x)):=
    physical_closed_shifted_tendsto (actual_free_fock_read_domain x) A α hα
  have hQY:Tendsto (fun m=>truncatedShiftedForm (B.cutoff m) (B.tests m) α) atTop (𝓝 (actualShiftedFockQ α hα y)):=
    physical_closed_shifted_tendsto (actual_free_fock_read_domain y) B α hα
  have H1:= (Real.continuous_sqrt.tendsto _).comp
    ((tendsto_const_nhds (x:=C)).mul ((hX.sub hY).norm.pow 2))
  have H2:= (Real.continuous_sqrt.tendsto _).comp
    ((tendsto_const_nhds (x:=2*C)).mul ((hX.norm.pow 2).add (hY.norm.pow 2)))
  apply le_of_tendsto_of_tendsto (hQX.sub hQY).abs (H1.mul H2)
  apply Eventually.of_forall
  intro m
  have H:=physical_full_graph_trunc_continuity (A.cutoff m) (B.cutoff m) (A.tests m) (B.tests m) α hα
  change _≤Real.sqrt (C*‖X m-Y m‖^2)*Real.sqrt (2*C*(‖X m‖^2+‖Y m‖^2))
  simp only [actual_free_fock_graph_normSq,actual_free_fock_read_sub,X,Y,actual_free_fock_trunc_read]
  exact H

theorem actual_shifted_fock_Q_continuous {q:ℕ}(α:ℝ)(hα:0≤α):
    Continuous (fun x:ActualFreeFockGraph ι q=>actualShiftedFockQ α hα x):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc0:Continuous (fun y:ActualFreeFockGraph ι q=>Real.sqrt (physicalFormBoundConstant ι α*‖y-x‖^2)):=
    Real.continuous_sqrt.comp (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have h0:Tendsto (fun y:ActualFreeFockGraph ι q=>Real.sqrt (physicalFormBoundConstant ι α*‖y-x‖^2)) (𝓝 x) (𝓝 0):=by
    simpa using hc0.tendsto x
  have hc1:Continuous (fun y:ActualFreeFockGraph ι q=>Real.sqrt (2*physicalFormBoundConstant ι α*(‖y‖^2+‖x‖^2))):=
    Real.continuous_sqrt.comp (continuous_const.mul ((continuous_norm.pow 2).add continuous_const))
  have h1:=hc1.tendsto x
  have H:=h0.mul h1
  rw [zero_mul] at H
  have HH:Tendsto (fun y:ActualFreeFockGraph ι q=>|actualShiftedFockQ α hα y-actualShiftedFockQ α hα x|) (𝓝 x) (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>abs_nonneg _) (fun y=>actual_shifted_fock_Q_difference α hα y x)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h:=HH.eventually (gt_mem_nhds he)
  filter_upwards [h] with y hy
  rwa [Real.dist_eq] 

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_shifted_fock_Q_difference
#print axioms NeutralFrohlichFock.actual_shifted_fock_Q_continuous
