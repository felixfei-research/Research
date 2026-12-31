import OseenActualMollifierContraction
open MeasureTheory Filter Set ContinuousLinearMap Metric Function
open scoped Convolution Pointwise
noncomputable section
namespace OseenStability
theorem mollKernel_support (δ:ℝ) (hδ:0<δ) (n:ℕ):
    support (mollKernel δ hδ n)⊆closedBall (0:V) δ := by
  rw [mollKernel,(mollBump δ hδ n).support_normed_eq]
  apply ball_subset_closedBall.trans
  apply closedBall_subset_closedBall
  change δ/((n:ℝ)+1)≤δ
  apply (div_le_iff₀ (by positivity :0<(n:ℝ)+1)).2
  nlinarith only [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem mollify_tsupport (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) {K:Set V}
    (hK:IsCompact K) (hf:support f⊆K) :
    tsupport (mollify δ hδ n f)⊆cthickening δ K := by
  apply closure_minimal _ isClosed_cthickening
  have hs:=support_convolution_subset (lsmul ℝ ℝ) (f:=mollKernel δ hδ n) (g:=f) (μ:=volume)
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=Set.mem_add.mp (hs hx)
  have ha':a∈closedBall (0:V) δ:=mollKernel_support δ hδ n ha
  have hb':b∈K:=hf hb
  apply mem_cthickening_of_dist_le _ b δ K hb'
  simpa [dist_eq_norm,Metric.mem_closedBall] using ha'

theorem mollify_compact (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (hf:HasCompactSupport f):
    HasCompactSupport (mollify δ hδ n f) :=
  (mollKernel_compact δ hδ n).convolution _ hf

theorem mollify_abs_bound (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ)
    (hf:LocallyIntegrable f volume) (M:ℝ) (hM:∀ x,|f x|≤M) (x:V):
    |mollify δ hδ n f x|≤M := by
  rw [mollify_as_integral]
  have hK:Integrable (mollKernel δ hδ n):=(mollBump δ hδ n).integrable_normed
  have hi:=mollify_integrand δ hδ n f hf x
  calc
    _ ≤ ∫ t,‖mollKernel δ hδ n t*f (x-t)‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t=>mollKernel δ hδ n t*f (x-t))
    _ ≤ ∫ t,mollKernel δ hδ n t*M := by
      apply integral_mono hi.norm (hK.mul_const _)
      intro t
      change ‖mollKernel δ hδ n t*f (x-t)‖≤mollKernel δ hδ n t*M
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mollKernel_nonneg δ hδ n t)]
      exact mul_le_mul_of_nonneg_left (hM _) (mollKernel_nonneg δ hδ n t)
    _ = M := by rw [integral_mul_const,mollKernel_integral,one_mul]

#print axioms mollify_tsupport
#print axioms mollify_abs_bound
end OseenStability
