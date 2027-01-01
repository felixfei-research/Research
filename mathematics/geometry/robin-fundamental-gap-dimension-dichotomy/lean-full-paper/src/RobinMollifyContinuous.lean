import RobinMollifyOperator
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff
namespace RobinFull
variable {dim : ℕ}
open EndoConnected
set_option maxHeartbeats 2000000
theorem robin_indicator_norm (K : Region dim) (u : BulkL2 K.carrier) :
    ‖(robin_indicator_memLp K (Lp.memLp u)).toLp ((K.carrier).indicator u)‖=‖u‖ := by
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict K.open_carrier.measurableSet,←Lp.norm_def]
theorem robin_mollLinear_norm (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (u : BulkL2 K.carrier) : ‖robinMollLinear K ε hε u‖≤‖u‖ := by
  let f:=(K.carrier).indicator (u:(Point dim)→ℝ)
  let hf:=robin_indicator_memLp K (Lp.memLp u)
  let g:=robinMollify dim ε hε f
  let hg:=robin_mollify_memLp dim ε hε f hf
  have H : robinMollLinear K ε hε u=endoLpRestrict Measure.restrict_le_self (hg.toLp g) := by
    rw [endo_Lp_restrict_actual]
    rfl
  rw [H]
  exact (endo_Lp_restrict_norm (show BulkMeasure K.carrier ≤ volume from Measure.restrict_le_self) _).trans ((robin_mollify_norm_bound dim ε hε f hf).trans_eq (robin_indicator_norm K u))
def robinMollOp (K : Region dim) (ε : ℝ) (hε : 0<ε) : BulkL2 K.carrier→L[ℝ] BulkL2 K.carrier :=
  (robinMollLinear K ε hε).mkContinuous 1 (fun u=>by simpa using robin_mollLinear_norm K ε hε u)

theorem robin_mollOp_actual (K : Region dim) (ε : ℝ) (hε : 0<ε)
    {f : (Point dim)→ℝ} (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    robinMollOp K ε hε (hf.toLp f)=
      (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (robin_mollify_smooth dim ε hε _ (robin_indicator_memLp K hf)).continuous).toLp
        (robinMollify dim ε hε ((K.carrier).indicator f)) := by
  exact MemLp.toLp_congr (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (robin_mollFun_smooth K ε hε (hf.toLp f)).continuous) _ (ae_of_all (BulkMeasure K.carrier) (congrFun (robin_mollFun_actual K ε hε hf)))
#print axioms robin_indicator_norm
#print axioms robin_mollLinear_norm
#print axioms robin_mollOp_actual
end RobinFull
