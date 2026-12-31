import SteklovActualSpectrum
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

theorem steklov_const_graph_smul (K : DiameterAlignedBody) (a : ℝ) :
    steklovConstantGraph K a = a • steklovConstantGraph K 1 := by
  apply steklov_graph_mass_injective K
  change (steklov_bulk_cont_memLp K continuous_const).toLp (fun _=>a)=
    a • (steklov_bulk_cont_memLp K continuous_const).toLp (fun _=>1)
  rw [←MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  exact ae_of_all _ (fun z=>by simp)

theorem steklov_const_graph_grad_zero (K : DiameterAlignedBody) (a : ℝ) :
    steklovDxMap K (steklovConstantGraph K a).val=0 ∧ steklovDyMap K (steklovConstantGraph K a).val=0 := by
  constructor
  · change (steklov_bulk_cont_memLp K (steklov_partial_cont contDiff_const 0)).toLp (steklovPartial 0 (fun _=>a))=0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact ((steklov_bulk_cont_memLp K (steklov_partial_cont contDiff_const 0)).coeFn_toLp).trans (ae_of_all _ (fun z=>by simp [steklovPartial]))
  · change (steklov_bulk_cont_memLp K (steklov_partial_cont contDiff_const 1)).toLp (steklovPartial 1 (fun _=>a))=0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact ((steklov_bulk_cont_memLp K (steklov_partial_cont contDiff_const 1)).coeFn_toLp).trans (ae_of_all _ (fun z=>by simp [steklovPartial]))

theorem steklov_const_trace_nonzero (K : DiameterAlignedBody) :
    steklovTraceMap K (steklovConstantGraph K 1).val≠0 := by
  intro h
  change (steklov_trace_cont_memLp K continuous_const).toLp (fun _=>1)=0 at h
  rw [Lp.eq_zero_iff_ae_eq_zero] at h
  have hAE := ((steklov_trace_cont_memLp K (u:=fun _=>1) continuous_const).coeFn_toLp).symm.trans h
  have H:=steklov_trace_ae_zero_chart K (Classical.choose_spec K.solid) continuous_const hAE 0
    (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num)
  norm_num at H

theorem steklov_actual_zero_eigenvalue (K : DiameterAlignedBody) : steklovActualEigenvalue K 0=0 := by
  let u:=steklovConstantGraph K 1
  have h:=steklov_actual_eigen_complement K 0 u (fun i=>Fin.elim0 i)
  obtain ⟨hx,hy⟩:=steklov_const_graph_grad_zero K 1
  change steklovDxMap K u.val=0 at hx
  change steklovDyMap K u.val=0 at hy
  rw [hx,hy] at h
  have hN : 0<‖steklovTraceMap K u.val‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (steklov_const_trace_nonzero K))
  have hLam := steklov_actual_eigenvalue_nonneg K 0
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,zero_sub] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hN) hLam

theorem steklov_actual_zero_mode_constant (K : DiameterAlignedBody) (n : ℕ)
    (h : steklovActualEigenvalue K n=0) :
    ∃ a : ℝ,steklovActualEigenfunction K n=steklovConstantGraph K a := by
  have H:=steklov_actual_weak_eigen K n (steklovActualEigenfunction K n)
  dsimp only at H
  rw [h,zero_mul,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at H
  have H0 : steklovDxMap K (steklovActualEigenfunction K n).val=0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ‖steklovDxMap K (steklovActualEigenfunction K n).val‖,sq_nonneg ‖steklovDyMap K (steklovActualEigenfunction K n).val‖]
  have H1 : steklovDyMap K (steklovActualEigenfunction K n).val=0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ‖steklovDyMap K (steklovActualEigenfunction K n).val‖,sq_nonneg ‖steklovDxMap K (steklovActualEigenfunction K n).val‖]
  exact steklov_zero_grad_constant K (Classical.choose_spec K.solid) _ H0 H1

private theorem steklov_two_orthogonal_not_same_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v u w : E} {a b : ℝ} (hv : ‖v‖=1) (hu : ‖u‖=1) (hO : ⟪v,u⟫_ℝ=0)
    (hV : v=a • w) (hU : u=b • w) : False := by
  rw [hV,hU,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at hO
  rw [hV,norm_smul] at hv
  rw [hU,norm_smul] at hu
  rcases mul_eq_zero.mp hO with ha0|hB
  · simp [ha0] at hv
  · rcases mul_eq_zero.mp hB with hb0|hw0
    · simp [hb0] at hu
    · have H : ‖w‖=0:=by nlinarith [norm_nonneg w]
      simp [H] at hu
theorem steklov_actual_eigenvalue_pos (K : DiameterAlignedBody) (n : ℕ) (hn : 0<n) :
    0<steklovActualEigenvalue K n := by
  by_contra! h
  have hLam:=le_antisymm h (steklov_actual_eigenvalue_nonneg K n)
  obtain ⟨a,ha⟩:=steklov_actual_zero_mode_constant K n hLam
  obtain ⟨b,hb⟩:=steklov_actual_zero_mode_constant K 0 (steklov_actual_zero_eigenvalue K)
  rw [steklov_const_graph_smul] at ha hb
  let S:=steklovActualSpectralData K
  let w:=steklovEnergyEquiv K (steklovConstantGraph K 1)
  have hnV : S.v n=a • w := by
    have H:=congrArg (steklovEnergyEquiv K) ha
    simpa only [steklovActualEigenfunction,ContinuousLinearEquiv.apply_symm_apply,map_smul] using H
  have h0V : S.v 0=b • w := by
    have H:=congrArg (steklovEnergyEquiv K) hb
    simpa only [steklovActualEigenfunction,ContinuousLinearEquiv.apply_symm_apply,map_smul] using H
  have hN := S.orthonormal.norm_eq_one n
  have h0 := S.orthonormal.norm_eq_one 0
  have hO := S.orthonormal.inner_eq_zero (ne_of_gt hn)
  exact @steklov_two_orthogonal_not_same_line (steklovEnergySpace K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) _ _ _ _ _ hN h0 hO hnV h0V
#print axioms steklov_actual_zero_eigenvalue
#print axioms steklov_actual_zero_mode_constant
#print axioms steklov_actual_eigenvalue_pos
end SharpSteklov
