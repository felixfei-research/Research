import SteklovMollifyContinuous
import EndoHilbertWeakSubsequence
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000
def steklovKernelAt (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε) (x : Plane) : SteklovBulkL2 K :=
  (steklov_bulk_cont_memLp K ((steklov_moll_kernel_smooth ε hε).continuous.comp
    (continuous_const.sub continuous_id))).toLp (fun y=>steklovMollKernel ε hε (x-y))

theorem steklov_mollFun_inner (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u : SteklovBulkL2 K) (x : Plane) :
    steklovMollFun K ε hε u x=⟪steklovKernelAt K ε hε x,u⟫_ℝ := by
  rw [steklovMollFun,steklov_mollify_reverse,L2.inner_def,←integral_indicator isOpen_interior.measurableSet]
  apply integral_congr_ae
  have H := (ae_restrict_iff' isOpen_interior.measurableSet).mp
    ((steklov_bulk_cont_memLp K ((steklov_moll_kernel_smooth ε hε).continuous.comp
      (continuous_const.sub continuous_id))).coeFn_toLp :
      (steklovKernelAt K ε hε x : Plane→ℝ)=ᵐ[steklovInteriorVolume K] fun y=>steklovMollKernel ε hε (x-y))
  filter_upwards [H] with y hy
  by_cases hD:y∈interior K.carrier
  · have hY : (steklovKernelAt K ε hε x : Plane→ℝ) y=steklovMollKernel ε hε (x-y) := hy hD
    simp [hD,hY,mul_comm]
  · simp [hD]

theorem steklov_kernelAt_uniform_bound (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0≤C ∧∀ x : Plane,‖steklovKernelAt K ε hε x‖≤C := by
  obtain ⟨M,hM⟩:= (steklov_moll_kernel_smooth ε hε).continuous.bounded_above_of_compact_support
    (steklov_moll_kernel_compact ε hε)
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  let C:=M*Real.sqrt ((steklovInteriorVolume K) univ).toReal
  refine ⟨C,by positivity,fun x=>?_⟩
  unfold steklovKernelAt
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤C),endo_memLp_norm_sq]
  have H : (∫ y,steklovMollKernel ε hε (x-y)^2 ∂steklovInteriorVolume K) ≤
      ∫ _y : Plane,M^2 ∂steklovInteriorVolume K := by
    apply integral_mono ((steklov_bulk_cont_memLp K ((steklov_moll_kernel_smooth ε hε).continuous.comp
      (continuous_const.sub continuous_id))).integrable_sq) (integrable_const _)
    intro y
    simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hM (x-y)) 2
  simpa [C,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,integral_const,smul_eq_mul,mul_comm] using H

theorem steklov_mollFun_weak_pointwise (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u : ℕ→SteklovBulkL2 K) (v : SteklovBulkL2 K)
    (hw : ∀ L : SteklovBulkL2 K→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 (L v))) (x : Plane) :
    Tendsto (fun n=>steklovMollFun K ε hε (u n) x) atTop (𝓝 (steklovMollFun K ε hε v x)) := by
  simp_rw [steklov_mollFun_inner]
  exact hw (innerSL ℝ (steklovKernelAt K ε hε x))
#print axioms steklov_mollFun_inner
#print axioms steklov_kernelAt_uniform_bound
#print axioms steklov_mollFun_weak_pointwise
end SharpSteklov
