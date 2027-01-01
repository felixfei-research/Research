import RobinMollifyContinuous
import EndoHilbertWeakSubsequence
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
open EndoConnected
set_option maxHeartbeats 2000000
def robinKernelAt (K : Region dim) (ε : ℝ) (hε : 0<ε) (x : (Point dim)) : BulkL2 K.carrier :=
  (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet ((robin_moll_kernel_smooth dim ε hε).continuous.comp
    (continuous_const.sub continuous_id))).toLp (fun y=>robinMollKernel dim ε hε (x-y))

theorem robin_mollFun_inner (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (u : BulkL2 K.carrier) (x : (Point dim)) :
    robinMollFun K ε hε u x=⟪robinKernelAt K ε hε x,u⟫_ℝ := by
  rw [robinMollFun,robin_mollify_reverse,L2.inner_def,←integral_indicator K.open_carrier.measurableSet]
  apply integral_congr_ae
  have H := (ae_restrict_iff' K.open_carrier.measurableSet).mp
    ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet ((robin_moll_kernel_smooth dim ε hε).continuous.comp
      (continuous_const.sub continuous_id))).coeFn_toLp :
      (robinKernelAt K ε hε x : (Point dim)→ℝ)=ᵐ[BulkMeasure K.carrier] fun y=>robinMollKernel dim ε hε (x-y))
  filter_upwards [H] with y hy
  by_cases hD:y∈K.carrier
  · have hY : (robinKernelAt K ε hε x : (Point dim)→ℝ) y=robinMollKernel dim ε hε (x-y) := hy hD
    simp [hD,hY,mul_comm]
  · simp [hD]

theorem robin_kernelAt_uniform_bound (K : Region dim) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0≤C ∧∀ x : (Point dim),‖robinKernelAt K ε hε x‖≤C := by
  obtain ⟨M,hM⟩:= (robin_moll_kernel_smooth dim ε hε).continuous.bounded_above_of_compact_support
    (robin_moll_kernel_compact dim ε hε)
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  let C:=M*Real.sqrt ((BulkMeasure K.carrier) univ).toReal
  refine ⟨C,by positivity,fun x=>?_⟩
  unfold robinKernelAt
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤C),endo_memLp_norm_sq]
  have H : (∫ y,robinMollKernel dim ε hε (x-y)^2 ∂BulkMeasure K.carrier) ≤
      ∫ _y : (Point dim),M^2 ∂BulkMeasure K.carrier := by
    apply integral_mono ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet ((robin_moll_kernel_smooth dim ε hε).continuous.comp
      (continuous_const.sub continuous_id))).integrable_sq) (integrable_const _)
    intro y
    simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hM (x-y)) 2
  simpa [C,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,integral_const,smul_eq_mul,mul_comm] using H

theorem robin_mollFun_weak_pointwise (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (u : ℕ→BulkL2 K.carrier) (v : BulkL2 K.carrier)
    (hw : ∀ L : BulkL2 K.carrier→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 (L v))) (x : (Point dim)) :
    Tendsto (fun n=>robinMollFun K ε hε (u n) x) atTop (𝓝 (robinMollFun K ε hε v x)) := by
  simp_rw [robin_mollFun_inner]
  exact hw (innerSL ℝ (robinKernelAt K ε hε x))
#print axioms robin_mollFun_inner
#print axioms robin_kernelAt_uniform_bound
#print axioms robin_mollFun_weak_pointwise
end RobinFull
