import RobinLocalMollifyStrong
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000
def robinMollFun (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (u : BulkL2 K.carrier) : (Point dim)→ℝ :=
  robinMollify dim ε hε ((K.carrier).indicator u)

theorem robin_mollifyFun_ae (K : Region dim) (ε : ℝ) (hε : 0<ε)
    {f g : (Point dim)→ℝ} (h : f=ᵐ[BulkMeasure K.carrier]g) (x : (Point dim)) :
    robinMollify dim ε hε ((K.carrier).indicator f) x =
    robinMollify dim ε hε ((K.carrier).indicator g) x := by
  rw [robin_mollify_reverse,robin_mollify_reverse]
  apply integral_congr_ae
  have H : (K.carrier).indicator f=ᵐ[volume] (K.carrier).indicator g :=
    (ae_eq_restrict_iff_indicator_ae_eq K.open_carrier.measurableSet).mp h
  filter_upwards [H] with y hy
  rw [hy]

theorem robin_mollFun_smooth (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (u : BulkL2 K.carrier) : ContDiff ℝ ∞ (robinMollFun K ε hε u) :=
  robin_mollify_smooth dim ε hε _ (robin_indicator_memLp K (Lp.memLp u))

theorem robin_mollFun_actual (K : Region dim) (ε : ℝ) (hε : 0<ε)
    {f : (Point dim)→ℝ} (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    robinMollFun K ε hε (hf.toLp f)=robinMollify dim ε hε ((K.carrier).indicator f) := by
  funext x
  exact robin_mollifyFun_ae K ε hε hf.coeFn_toLp x

theorem robin_mollFun_add (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (u v : BulkL2 K.carrier) : robinMollFun K ε hε (u+v)=
      robinMollFun K ε hε u+robinMollFun K ε hε v := by
  funext x
  unfold robinMollFun
  change robinMollify dim ε hε _ x=robinMollify dim ε hε _ x+robinMollify dim ε hε _ x
  rw [robin_mollifyFun_ae K ε hε (Lp.coeFn_add u v),robin_mollify_reverse,robin_mollify_reverse,robin_mollify_reverse]
  have E : (fun y=>robinMollKernel dim ε hε (x-y)*((K.carrier).indicator (u+v : (Point dim)→ℝ)) y)=
      fun y=>robinMollKernel dim ε hε (x-y)*((K.carrier).indicator u) y+
        robinMollKernel dim ε hε (x-y)*((K.carrier).indicator v) y := by
    funext y
    by_cases hy:y∈K.carrier <;> simp [hy,mul_add]
  rw [E,integral_add]
  · have H := ((robin_moll_kernel_compact dim ε hε).convolutionExists_right (lsmul ℝ ℝ)
      ((robin_indicator_memLp K (Lp.memLp u)).locallyIntegrable (by norm_num))
      (robin_moll_kernel_smooth dim ε hε).continuous x)
    change Integrable (fun y=>((K.carrier).indicator u) y*robinMollKernel dim ε hε (x-y)) at H
    simpa only [mul_comm] using H
  · have H := ((robin_moll_kernel_compact dim ε hε).convolutionExists_right (lsmul ℝ ℝ)
      ((robin_indicator_memLp K (Lp.memLp v)).locallyIntegrable (by norm_num))
      (robin_moll_kernel_smooth dim ε hε).continuous x)
    change Integrable (fun y=>((K.carrier).indicator v) y*robinMollKernel dim ε hε (x-y)) at H
    simpa only [mul_comm] using H

theorem robin_mollFun_smul (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (a : ℝ) (u : BulkL2 K.carrier) : robinMollFun K ε hε (a • u)=
      a • robinMollFun K ε hε u := by
  funext x
  unfold robinMollFun
  change robinMollify dim ε hε _ x=a*robinMollify dim ε hε _ x
  rw [robin_mollifyFun_ae K ε hε (Lp.coeFn_smul a u),robin_mollify_reverse,robin_mollify_reverse]
  have E : (fun y=>robinMollKernel dim ε hε (x-y)*((K.carrier).indicator (a • u : (Point dim)→ℝ)) y)=
      fun y=>a*(robinMollKernel dim ε hε (x-y)*((K.carrier).indicator u) y) := by
    funext y
    by_cases hy:y∈K.carrier <;> simp [hy,smul_eq_mul,mul_left_comm]
  rw [E,integral_const_mul]

def robinMollLinear (K : Region dim) (ε : ℝ) (hε : 0<ε) :
    BulkL2 K.carrier→ₗ[ℝ] BulkL2 K.carrier where
  toFun u := (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (robin_mollFun_smooth K ε hε u).continuous).toLp (robinMollFun K ε hε u)
  map_add' u v := by
    rw [←MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (robin_mollFun_add K ε hε u v)))
  map_smul' a u := by
    change _ = a • _
    rw [←MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (robin_mollFun_smul K ε hε a u)))

#print axioms robin_mollFun_actual
#print axioms robin_mollFun_add
#print axioms robin_mollFun_smul
end RobinFull
