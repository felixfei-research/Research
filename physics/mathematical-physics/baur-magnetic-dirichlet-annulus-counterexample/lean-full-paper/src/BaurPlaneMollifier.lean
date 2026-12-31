import BaurDiskClosedLower
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
noncomputable section
open Real Set Filter MeasureTheory ContinuousLinearMap Metric Function
open scoped Topology ENNReal NNReal Convolution Pointwise
namespace BaurAnnulus
set_option maxHeartbeats 1600000

def baurMollBump (δ:ℝ) (hδ:0<δ) (n:ℕ):ContDiffBump (0:ℂ) :=
  ⟨δ/(2*((n:ℝ)+1)),δ/((n:ℝ)+1),by positivity,by
    apply div_lt_div_of_pos_left hδ (by positivity)
    have h:0<(n:ℝ)+1:=by positivity
    linarith⟩

def baurMollKernel (δ:ℝ) (hδ:0<δ) (n:ℕ):ℂ→ℝ := (baurMollBump δ hδ n).normed volume

def baurMollBilinear : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ

def baurMollify (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ):ℂ→ℂ :=
  baurMollKernel δ hδ n ⋆[baurMollBilinear,volume] f

theorem baur_moll_kernel_smooth (δ:ℝ) (hδ:0<δ) (n:ℕ):
    ContDiff ℝ (↑(⊤:ℕ∞)) (baurMollKernel δ hδ n) := by
  exact (baurMollBump δ hδ n).contDiff_normed

theorem baur_moll_kernel_compact (δ:ℝ) (hδ:0<δ) (n:ℕ):
    HasCompactSupport (baurMollKernel δ hδ n) := (baurMollBump δ hδ n).hasCompactSupport_normed

theorem baur_moll_kernel_nonneg (δ:ℝ) (hδ:0<δ) (n:ℕ) (z:ℂ):
    0≤baurMollKernel δ hδ n z :=(baurMollBump δ hδ n).nonneg_normed z

theorem baur_moll_kernel_integral (δ:ℝ) (hδ:0<δ) (n:ℕ):
    (∫ z,baurMollKernel δ hδ n z)=1 := (baurMollBump δ hδ n).integral_normed

theorem baur_mollify_smooth (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ) (hf:LocallyIntegrable f volume):
    ContDiff ℝ (↑(⊤:ℕ∞)) (baurMollify δ hδ n f) :=
  (baur_moll_kernel_compact δ hδ n).contDiff_convolution_left baurMollBilinear (baur_moll_kernel_smooth δ hδ n) hf

theorem baur_mollify_integrand (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ)
    (hf:LocallyIntegrable f volume) (x:ℂ):
    Integrable (fun t=>baurMollKernel δ hδ n t • f (x-t)) := by
  have H:ConvolutionExistsAt (baurMollKernel δ hδ n) f x (baurMollBilinear) volume :=
    (baur_moll_kernel_compact δ hδ n).convolutionExists_left baurMollBilinear (baur_moll_kernel_smooth δ hδ n).continuous hf x
  exact H

theorem baur_mollify_ae_tendsto (δ:ℝ) (hδ:0<δ) (f:ℂ→ℂ) (hf:LocallyIntegrable f volume):
    ∀ᵐ x ∂volume,Tendsto (fun n=>baurMollify δ hδ n f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K:=2) (φ:=baurMollBump δ hδ) ?_ ?_ hf
  · change Tendsto (fun n:ℕ=>δ/((n:ℝ)+1)) atTop (𝓝 0)
    have h:=tendsto_natCast_atTop_atTop (R:=ℝ)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (h.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))).const_mul δ
  · apply Eventually.of_forall;intro n
    change δ/((n:ℝ)+1)≤2*(δ/(2*((n:ℝ)+1)))
    have hh:0<(n:ℝ)+1:=by positivity
    field_simp <;> norm_num

theorem baur_moll_kernel_support (δ:ℝ) (hδ:0<δ) (n:ℕ):
    Function.support (baurMollKernel δ hδ n)⊆closedBall (0:ℂ) δ := by
  rw [baurMollKernel,(baurMollBump δ hδ n).support_normed_eq]
  apply ball_subset_closedBall.trans
  apply closedBall_subset_closedBall
  change δ/((n:ℝ)+1)≤δ
  apply (div_le_iff₀ (by positivity :0<(n:ℝ)+1)).2
  nlinarith only [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem baur_mollify_tsupport (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ) {K:Set ℂ}
    (hK:IsCompact K) (hf:Function.support f⊆K) :
    tsupport (baurMollify δ hδ n f)⊆cthickening δ K := by
  apply closure_minimal _ isClosed_cthickening
  have hs:=support_convolution_subset (baurMollBilinear) (f:=baurMollKernel δ hδ n) (g:=f) (μ:=volume)
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=Set.mem_add.mp (hs hx)
  have ha':a∈closedBall (0:ℂ) δ:=baur_moll_kernel_support δ hδ n ha
  have hb':b∈K:=hf hb
  apply mem_cthickening_of_dist_le _ b δ K hb'
  simpa [dist_eq_norm,Metric.mem_closedBall] using ha'

theorem baur_mollify_compact (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ) (hf:HasCompactSupport f):
    HasCompactSupport (baurMollify δ hδ n f):=
  (baur_moll_kernel_compact δ hδ n).convolution baurMollBilinear hf

theorem baur_mollify_norm_bound (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:ℂ→ℂ)
    (hf:LocallyIntegrable f volume) (M:ℝ) (hM:∀ x,‖f x‖≤M) (x:ℂ):
    ‖baurMollify δ hδ n f x‖≤M := by
  change ‖∫ t,baurMollKernel δ hδ n t • f (x-t)‖≤M
  have hK:Integrable (baurMollKernel δ hδ n):=(baurMollBump δ hδ n).integrable_normed
  have hi:=baur_mollify_integrand δ hδ n f hf x
  calc
    _≤∫ t,‖baurMollKernel δ hδ n t • f (x-t)‖ := norm_integral_le_integral_norm _
    _≤∫ t,baurMollKernel δ hδ n t*M := by
      apply integral_mono hi.norm (hK.mul_const _)
      intro t
      dsimp only
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (baur_moll_kernel_nonneg δ hδ n t)]
      exact mul_le_mul_of_nonneg_left (hM _) (baur_moll_kernel_nonneg δ hδ n t)
    _=M := by rw [integral_mul_const,baur_moll_kernel_integral,one_mul]

theorem baur_mollify_L2_bounded_compact (δ:ℝ) (hδ:0<δ) (f:ℂ→ℂ)
    (hf:MemLp f 2 volume) (hc:HasCompactSupport f) (M:ℝ) (hM:∀ z,‖f z‖≤M):
    Tendsto (fun n=>baurPlaneToLp (baurMollify δ hδ n f)) atTop (𝓝 (baurPlaneToLp f)) := by
  have hloc:=hf.locallyIntegrable (by norm_num)
  have hMem(n:ℕ):MemLp (baurMollify δ hδ n f) 2 volume :=
    (baur_mollify_smooth δ hδ n f hloc).continuous.memLp_of_hasCompactSupport (baur_mollify_compact δ hδ n f hc)
  apply baur_plane_Lp_tendsto_square hMem hf
  let K:=cthickening δ (tsupport f)
  have hKc:IsCompact K:=hc.isCompact.cthickening
  have hfK:tsupport f⊆K:=self_subset_cthickening _
  have hmK(n:ℕ):tsupport (baurMollify δ hδ n f)⊆K:=
    baur_mollify_tsupport δ hδ n f hc.isCompact subset_closure
  have hb:Integrable (K.indicator (fun _=>(2*M)^2)) :=
    (integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne)
  have H:=MeasureTheory.tendsto_integral_of_dominated_convergence (K.indicator (fun _=>(2*M)^2))
    (F:=fun n z=>‖baurMollify δ hδ n f z-f z‖^2) (f:=fun _=>0)
    (fun n=>((hMem n).sub hf).aestronglyMeasurable.norm.pow 2) hb ?_ ?_
  · simpa using H
  · intro n
    apply ae_of_all _
    intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hz:z∈K
    · rw [indicator_of_mem hz]
      have H:‖baurMollify δ hδ n f z-f z‖≤2*M:=
        (norm_sub_le _ _).trans (by linarith [baur_mollify_norm_bound δ hδ n f hloc M hM z,hM z])
      exact pow_le_pow_left₀ (norm_nonneg _) H 2
    · rw [indicator_of_notMem hz]
      have h1:f z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hfK h))
      have h2:baurMollify δ hδ n f z=0:=image_eq_zero_of_notMem_tsupport (fun h=>hz (hmK n h))
      simp [h1,h2]
  · filter_upwards [baur_mollify_ae_tendsto δ hδ f hloc] with z hz
    simpa using ((hz.sub (tendsto_const_nhds (x:=f z))).norm.pow 2)

#print axioms baur_mollify_smooth
#print axioms baur_mollify_ae_tendsto
#print axioms baur_mollify_tsupport
#print axioms baur_mollify_L2_bounded_compact
end BaurAnnulus
