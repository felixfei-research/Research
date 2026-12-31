import SteklovLocalMollifyUniformGap
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace SharpSteklov
set_option maxHeartbeats 3000000
def steklovMollFun (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u : SteklovBulkL2 K) : Plane→ℝ :=
  steklovMollify ε hε ((interior K.carrier).indicator u)

theorem steklov_mollifyFun_ae (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    {f g : Plane→ℝ} (h : f=ᵐ[steklovInteriorVolume K]g) (x : Plane) :
    steklovMollify ε hε ((interior K.carrier).indicator f) x =
    steklovMollify ε hε ((interior K.carrier).indicator g) x := by
  rw [steklov_mollify_reverse,steklov_mollify_reverse]
  apply integral_congr_ae
  have H : (interior K.carrier).indicator f=ᵐ[volume] (interior K.carrier).indicator g :=
    (ae_eq_restrict_iff_indicator_ae_eq isOpen_interior.measurableSet).mp h
  filter_upwards [H] with y hy
  rw [hy]

theorem steklov_mollFun_smooth (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u : SteklovBulkL2 K) : ContDiff ℝ ∞ (steklovMollFun K ε hε u) :=
  steklov_mollify_smooth ε hε _ (steklov_indicator_memLp K (Lp.memLp u))

theorem steklov_mollFun_actual (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    steklovMollFun K ε hε (hf.toLp f)=steklovMollify ε hε ((interior K.carrier).indicator f) := by
  funext x
  exact steklov_mollifyFun_ae K ε hε hf.coeFn_toLp x

theorem steklov_mollFun_add (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u v : SteklovBulkL2 K) : steklovMollFun K ε hε (u+v)=
      steklovMollFun K ε hε u+steklovMollFun K ε hε v := by
  funext x
  unfold steklovMollFun
  change steklovMollify ε hε _ x=steklovMollify ε hε _ x+steklovMollify ε hε _ x
  rw [steklov_mollifyFun_ae K ε hε (Lp.coeFn_add u v),steklov_mollify_reverse,steklov_mollify_reverse,steklov_mollify_reverse]
  have E : (fun y=>steklovMollKernel ε hε (x-y)*((interior K.carrier).indicator (u+v : Plane→ℝ)) y)=
      fun y=>steklovMollKernel ε hε (x-y)*((interior K.carrier).indicator u) y+
        steklovMollKernel ε hε (x-y)*((interior K.carrier).indicator v) y := by
    funext y
    by_cases hy:y∈interior K.carrier <;> simp [hy,mul_add]
  rw [E,integral_add]
  · have H := ((steklov_moll_kernel_compact ε hε).convolutionExists_right (lsmul ℝ ℝ)
      ((steklov_indicator_memLp K (Lp.memLp u)).locallyIntegrable (by norm_num))
      (steklov_moll_kernel_smooth ε hε).continuous x)
    change Integrable (fun y=>((interior K.carrier).indicator u) y*steklovMollKernel ε hε (x-y)) at H
    simpa only [mul_comm] using H
  · have H := ((steklov_moll_kernel_compact ε hε).convolutionExists_right (lsmul ℝ ℝ)
      ((steklov_indicator_memLp K (Lp.memLp v)).locallyIntegrable (by norm_num))
      (steklov_moll_kernel_smooth ε hε).continuous x)
    change Integrable (fun y=>((interior K.carrier).indicator v) y*steklovMollKernel ε hε (x-y)) at H
    simpa only [mul_comm] using H

theorem steklov_mollFun_smul (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (a : ℝ) (u : SteklovBulkL2 K) : steklovMollFun K ε hε (a • u)=
      a • steklovMollFun K ε hε u := by
  funext x
  unfold steklovMollFun
  change steklovMollify ε hε _ x=a*steklovMollify ε hε _ x
  rw [steklov_mollifyFun_ae K ε hε (Lp.coeFn_smul a u),steklov_mollify_reverse,steklov_mollify_reverse]
  have E : (fun y=>steklovMollKernel ε hε (x-y)*((interior K.carrier).indicator (a • u : Plane→ℝ)) y)=
      fun y=>a*(steklovMollKernel ε hε (x-y)*((interior K.carrier).indicator u) y) := by
    funext y
    by_cases hy:y∈interior K.carrier <;> simp [hy,smul_eq_mul,mul_left_comm]
  rw [E,integral_const_mul]

def steklovMollLinear (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε) :
    SteklovBulkL2 K→ₗ[ℝ] SteklovBulkL2 K where
  toFun u := (steklov_bulk_cont_memLp K (steklov_mollFun_smooth K ε hε u).continuous).toLp (steklovMollFun K ε hε u)
  map_add' u v := by
    rw [←MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (steklov_mollFun_add K ε hε u v)))
  map_smul' a u := by
    change _ = a • _
    rw [←MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun (steklov_mollFun_smul K ε hε a u)))

#print axioms steklov_mollFun_actual
#print axioms steklov_mollFun_add
#print axioms steklov_mollFun_smul
end SharpSteklov
