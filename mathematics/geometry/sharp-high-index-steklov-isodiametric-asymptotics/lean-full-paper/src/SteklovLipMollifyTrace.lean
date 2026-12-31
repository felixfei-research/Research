import SteklovMollifyWeakStrong
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000
theorem steklov_lip_local_mollify_gap (K : DiameterAlignedBody)
    {ε : ℝ} (hε : 0<ε) {y : Plane} (hy : closedBall y ε⊆interior K.carrier)
    {u : Plane→ℝ} (hu : Continuous u) {L : ℝ≥0} (hL : LipschitzOnWith L u K.carrier) :
    ‖u y-steklovMollify ε hε ((interior K.carrier).indicator u) y‖≤(L:ℝ)*ε := by
  have hyK : y∈K.carrier := interior_subset (hy (mem_closedBall_self hε.le))
  let k:=steklovMollKernel ε hε
  have H:=steklov_local_mollify_gap_point K hε hy hu
  have H' : (∫ t,k t*(u y-u (y-t))^2) ≤ ∫ t,k t*((L:ℝ)*ε)^2 := by
    have hC : Continuous (fun t=>k t*(u y-u (y-t))^2) :=
      (steklov_moll_kernel_smooth ε hε).continuous.mul ((continuous_const.sub (hu.comp (continuous_const.sub continuous_id))).pow 2)
    have hComp : HasCompactSupport (fun t=>k t*(u y-u (y-t))^2) := by
      apply (steklov_moll_kernel_compact ε hε).mono
      intro x hx
      by_contra h
      exact hx (by simp [k,Function.notMem_support.mp h])
    apply integral_mono (hC.integrable_of_hasCompactSupport hComp) ((steklovMollBump ε hε).integrable_normed.mul_const _)
    intro t
    by_cases hkt:k t=0
    · change k t * _ ≤ k t * _
      simp [hkt]
    · apply mul_le_mul_of_nonneg_left _ (steklov_moll_kernel_nonneg ε hε t)
      have ht : ‖t‖≤ε := le_of_lt (by simpa [mem_ball,dist_zero_right] using steklov_moll_kernel_support ε hε hkt)
      have hyt : y-t∈K.carrier := interior_subset (hy (by rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg];exact ht))
      have HH := hL.dist_le_mul y hyK (y-t) hyt
      rw [dist_eq_norm,dist_eq_norm,sub_sub_cancel] at HH
      have HH' := HH.trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
      simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) HH' 2
  have hk : (∫ t,k t)=1:=steklov_moll_kernel_integral ε hε
  rw [integral_mul_const,hk,one_mul] at H'
  apply le_of_sq_le_sq _ (by positivity)
  simpa [Real.norm_eq_abs,sq_abs] using H.trans H'

theorem steklov_traceLp_norm_of_bound (K : DiameterAlignedBody) {f : Plane→ℝ}
    (hf : MemLp f 2 (steklovBoundaryVolume K)) {a : ℝ} (ha : 0≤a)
    (hab : ∀ᵐ x ∂steklovBoundaryVolume K,‖f x‖≤a) :
    ‖hf.toLp f‖≤a*Real.sqrt ((steklovBoundaryVolume K) univ).toReal := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [endo_memLp_norm_sq,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  have H := integral_mono_ae hf.integrable_sq (integrable_const (a^2)) (hab.mono fun x hx=>by
    simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hx 2)
  simpa [integral_const,smul_eq_mul,mul_comm] using H
#print axioms steklov_lip_local_mollify_gap
#print axioms steklov_traceLp_norm_of_bound
end SharpSteklov
