import SteklovMollifyOperator
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000
theorem steklov_indicator_norm (K : DiameterAlignedBody) (u : SteklovBulkL2 K) :
    ‖(steklov_indicator_memLp K (Lp.memLp u)).toLp ((interior K.carrier).indicator u)‖=‖u‖ := by
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict isOpen_interior.measurableSet,←Lp.norm_def]
theorem steklov_mollLinear_norm (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u : SteklovBulkL2 K) : ‖steklovMollLinear K ε hε u‖≤‖u‖ := by
  let f:=(interior K.carrier).indicator (u:Plane→ℝ)
  let hf:=steklov_indicator_memLp K (Lp.memLp u)
  let g:=steklovMollify ε hε f
  let hg:=steklov_mollify_memLp ε hε f hf
  have H : steklovMollLinear K ε hε u=endoLpRestrict Measure.restrict_le_self (hg.toLp g) := by
    rw [endo_Lp_restrict_actual]
    rfl
  rw [H]
  exact (endo_Lp_restrict_norm (show steklovInteriorVolume K ≤ volume from Measure.restrict_le_self) _).trans ((steklov_mollify_norm_bound ε hε f hf).trans_eq (steklov_indicator_norm K u))
def steklovMollOp (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε) : SteklovBulkL2 K→L[ℝ] SteklovBulkL2 K :=
  (steklovMollLinear K ε hε).mkContinuous 1 (fun u=>by simpa using steklov_mollLinear_norm K ε hε u)

theorem steklov_mollOp_actual (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    steklovMollOp K ε hε (hf.toLp f)=
      (steklov_bulk_cont_memLp K (steklov_mollify_smooth ε hε _ (steklov_indicator_memLp K hf)).continuous).toLp
        (steklovMollify ε hε ((interior K.carrier).indicator f)) := by
  exact MemLp.toLp_congr (steklov_bulk_cont_memLp K (steklov_mollFun_smooth K ε hε (hf.toLp f)).continuous) _ (ae_of_all (steklovInteriorVolume K) (congrFun (steklov_mollFun_actual K ε hε hf)))
#print axioms steklov_indicator_norm
#print axioms steklov_mollLinear_norm
#print axioms steklov_mollOp_actual
end SharpSteklov
