import RobinMollifier
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology Convolution
namespace RobinFull
set_option maxHeartbeats 1300000
theorem robin_mollify_lip {dim : ℕ} {f : Point dim→ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0<ε) :
    LipschitzWith L (robinMollify dim ε hε f) ∧
    ∀ x,|robinMollify dim ε hε f x-f x| ≤(L:ℝ)*ε := by
  let k:=robinMollKernel dim ε hε
  have hF:LocallyIntegrable f volume:=hf.continuous.locallyIntegrable
  have hK:Integrable k volume:=(robin_moll_kernel_smooth dim ε hε).continuous.integrable_of_hasCompactSupport (robin_moll_kernel_compact dim ε hε)
  have hI (x:Point dim):Integrable (fun t=>k t*f (x-t)):=robin_mollify_integrand dim ε hε f hF x
  have hM (x:Point dim):robinMollify dim ε hε f x=∫ t,k t*f (x-t):=rfl
  have hB (x y:Point dim) : |robinMollify dim ε hε f x-robinMollify dim ε hε f y| ≤(L:ℝ)*dist x y := by
    rw [hM,hM,←integral_sub (hI x) (hI y),←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have H : (∫ t,k t*((L:ℝ)*dist x y))=(L:ℝ)*dist x y := by
      rw [integral_mul_const,robin_moll_kernel_integral,one_mul]
    rw [←H]
    apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      (hK.mul_const _)
    filter_upwards with t
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (robin_moll_kernel_nonneg dim ε hε t),←Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_sub_right] using hf.dist_le_mul (x-t) (y-t))
      (robin_moll_kernel_nonneg dim ε hε t)
  refine ⟨LipschitzWith.of_dist_le_mul (fun x y=>by simpa only [Real.dist_eq] using hB x y),?_⟩
  intro x
  have hConst : (∫ t,k t*f x)=f x:=by rw [integral_mul_const,robin_moll_kernel_integral,one_mul]
  rw [hM,←hConst,←integral_sub (hI x) (hK.mul_const _),←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have H : (∫ t,k t*((L:ℝ)*ε))=(L:ℝ)*ε:=by rw [integral_mul_const,robin_moll_kernel_integral,one_mul]
  rw [←H]
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) (hK.mul_const _)
  filter_upwards with t
  by_cases ht:t∈Function.support k
  · have hT:dist t 0<ε:=robin_moll_kernel_support dim ε hε ht
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (robin_moll_kernel_nonneg dim ε hε t),←Real.dist_eq]
    apply mul_le_mul_of_nonneg_left _ (robin_moll_kernel_nonneg dim ε hε t)
    calc
      dist (f (x-t)) (f x)≤(L:ℝ)*dist (x-t) x:=hf.dist_le_mul _ _
      _≤(L:ℝ)*ε:=by rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,←dist_zero_right];exact mul_le_mul_of_nonneg_left hT.le L.coe_nonneg
  · have h0 : k t=0:=Function.notMem_support.mp ht
    simp [h0]
#print axioms robin_mollify_lip
end RobinFull
