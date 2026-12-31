import SteklovMollifyWeakPairing
import SteklovGraphMollifyGap
noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal InnerProductSpace
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
theorem steklov_mollOp_weak_strong (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (u : ℕ→SteklovBulkL2 K) (v : SteklovBulkL2 K) (M : ℝ) (hM : ∀ n,‖u n‖≤M)
    (hv : ‖v‖≤M)
    (hw : ∀ L : SteklovBulkL2 K→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 (L v))) :
    Tendsto (fun n=>steklovMollOp K ε hε (u n)) atTop (𝓝 (steklovMollOp K ε hε v)) := by
  obtain ⟨C,hC,hBound⟩:=steklov_kernelAt_uniform_bound K ε hε
  have hM0 := (norm_nonneg _).trans hv
  let F (n : ℕ) (x : Plane):=steklovMollFun K ε hε (u n) x-steklovMollFun K ε hε v x
  have hSmooth (n : ℕ) : Continuous (F n):=(steklov_mollFun_smooth K ε hε (u n)).continuous.sub (steklov_mollFun_smooth K ε hε v).continuous
  have hBoundF (n : ℕ) (x : Plane) : ‖F n x‖≤2*C*M := by
    unfold F
    rw [steklov_mollFun_inner,steklov_mollFun_inner,←inner_sub_right]
    apply (norm_inner_le_norm _ _).trans
    rw [show 2*C*M=C*(2*M) by ring]
    exact mul_le_mul (hBound x) ((norm_sub_le (u n) v).trans (by linarith [hM n,hv])) (norm_nonneg _) hC
  have H : Tendsto (fun n=>∫ x,(F n x)^2 ∂steklovInteriorVolume K) atTop (𝓝 0) := by
    have H0 := tendsto_integral_of_dominated_convergence (μ:=steklovInteriorVolume K)
      (F:=fun n x=>(F n x)^2) (f:=fun _=>0) (fun _=>(2*C*M)^2)
      (fun n=>((hSmooth n).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n=>ae_of_all _ fun x=>by
        simpa [norm_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (hBoundF n x) 2)
      (ae_of_all _ fun x=>by
        have h:=steklov_mollFun_weak_pointwise K ε hε u v hw x
        have H:= (h.sub (tendsto_const_nhds (x:=steklovMollFun K ε hε v x))).pow 2
        simpa [F] using H)
    simpa using H0
  have H' : Tendsto (fun n=>‖steklovMollOp K ε hε (u n)-steklovMollOp K ε hε v‖^2) atTop (𝓝 0) := by
    convert H using 1
    funext n
    change ‖(steklov_bulk_cont_memLp K (steklov_mollFun_smooth K ε hε (u n)).continuous).toLp _-
      (steklov_bulk_cont_memLp K (steklov_mollFun_smooth K ε hε v).continuous).toLp _‖^2=_
    rw [←MemLp.toLp_sub,endo_memLp_norm_sq]
    rfl
  apply Metric.tendsto_atTop.mpr
  intro η hη
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp H' (η^2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have Hn:=hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at Hn
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hη.le).mp Hn
#print axioms steklov_mollOp_weak_strong
end SharpSteklov
