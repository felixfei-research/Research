import SemidiskCircleMeanODE
import SemidiskJ0Comparison
noncomputable section
open Set Filter MeasureTheory SemidiskModel VirasoroDistance
open scoped Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000

def circleW (f:Point→ℝ) (x:Point) (k r:ℝ):ℝ :=
  scaledJ0 k r * (r*circleMeanD f x r) - (r*scaledJ0D k r)*circleMean f x r

theorem circleW_deriv {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (k r:ℝ) :
    HasDerivAt (circleW f x k)
      (scaledJ0 k r*(r*circleMeanDD f x r+circleMeanD f x r+k^2*r*circleMean f x r)) r := by
  have H:=((scaledJ0_deriv k r).mul ((hasDerivAt_id r).mul (circleMeanD_deriv hf x r))).sub
    ((scaledJ0_flux_deriv k r).mul (circleMean_deriv hf x r))
  convert H using 1
  simp only [id_eq,Pi.mul_apply]
  ring

theorem circleMean_helmholtz_pos {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) (k r:ℝ)
    (hr:0≤r) (hP:∀ θ,0≤planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ)) :
    0≤r*circleMeanDD f x r+circleMeanD f x r+k^2*r*circleMean f x r := by
  rw [circleMean_lap_identity hf]
  have hT:0<turn:=by unfold turn;positivity
  have hc0:Continuous (circlePoint x r):=by unfold circlePoint;exact continuous_const.add (continuous_const.smul circleE_smooth.continuous)
  have hD:Continuous (planarLaplacian f) := by
    unfold planarLaplacian
    exact continuous_finset_sum _ (fun i _=>(contDiff_partial (contDiff_partial hf i) i).continuous)
  have h1:Continuous (fun θ=>planarLaplacian f (circlePoint x r θ)):=hD.comp hc0
  have h2:Continuous (fun θ=>k^2*f (circlePoint x r θ)):=continuous_const.mul (hf.continuous.comp hc0)
  have H:=intervalIntegral.integral_nonneg (μ:=volume) hT.le (fun θ _=>hP θ)
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at H
  unfold circleMean
  have h:=mul_nonneg hr (div_nonneg H hT.le)
  ring_nf at h ⊢
  exact h

theorem circleMean_lower {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) {k R:ℝ}
    (hk:0≤k) (hR:0<R) (hsmall:k*R≤1)
    (hP:∀ r∈Icc (0:ℝ) R,∀ θ,0≤planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ))
    (r:ℝ) (hr:r∈Icc 0 R) : f x*scaledJ0 k r≤circleMean f x r := by
  have hJ (t:ℝ) (ht:t∈Icc 0 R):0<scaledJ0 k t := by
    have H:|k*t|≤1 := by rw [abs_of_nonneg (mul_nonneg hk ht.1)];exact (mul_le_mul_of_nonneg_left ht.2 hk).trans hsmall
    exact lt_of_lt_of_le (by norm_num) (j0_small_lower H)
  have hW:MonotoneOn (circleW f x k) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t=>(circleW_deriv hf x k t).continuousAt)).continuousOn
    · intro t ht;exact (circleW_deriv hf x k t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht':t∈Icc 0 R:=Ioo_subset_Icc_self ht
      rw [(circleW_deriv hf x k t).deriv]
      exact mul_nonneg (hJ t ht').le (circleMean_helmholtz_pos hf x k t ht.1.le (hP t ht'))
  have hW0(t:ℝ) (ht:t∈Icc 0 R):0≤circleW f x k t := by
    have H:=hW (show 0∈Icc (0:ℝ) R from ⟨le_rfl,hR.le⟩) ht ht.1
    simpa [circleW] using H
  let Q(t:ℝ):ℝ:=circleMean f x t/scaledJ0 k t
  have hQ(t:ℝ) (ht:t∈Icc 0 R):HasDerivAt Q
      ((circleMeanD f x t*scaledJ0 k t-circleMean f x t*scaledJ0D k t)/(scaledJ0 k t)^2) t :=
    (circleMean_deriv hf x t).div (scaledJ0_deriv k t) (hJ t ht).ne'
  have hMon:MonotoneOn Q (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht;exact (hQ t ht).continuousAt.continuousWithinAt
    · intro t ht;exact (hQ t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht':t∈Icc 0 R:=Ioo_subset_Icc_self ht
      rw [(hQ t ht').deriv]
      apply div_nonneg _ (sq_nonneg _)
      have H:=hW0 t ht'
      apply (mul_nonneg_iff_of_pos_left ht.1).mp
      convert H using 1
      unfold circleW
      ring
  have H:=hMon (show 0∈Icc (0:ℝ) R from ⟨le_rfl,hR.le⟩) hr hr.1
  change circleMean f x 0/scaledJ0 k 0≤circleMean f x r/scaledJ0 k r at H
  rw [circleMean_zero,scaledJ0_zero,div_one] at H
  exact (le_div_iff₀ (hJ r hr)).mp H

theorem circleMean_exact {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) {k R:ℝ}
    (hk:0≤k) (hR:0<R) (hsmall:k*R≤1)
    (hP:∀ r∈Icc (0:ℝ) R,∀ θ,planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ)=0)
    (r:ℝ) (hr:r∈Icc 0 R) : f x*scaledJ0 k r=circleMean f x r := by
  apply le_antisymm (circleMean_lower hf x hk hR hsmall (fun t ht θ=>(hP t ht θ).symm.le) r hr)
  have hneg:planarLaplacian (-f)= -planarLaplacian f := by
    funext z
    unfold planarLaplacian
    have H(i:Fin 2):(fun w=>fderiv ℝ (-f) w (axis i))= -(fun w=>fderiv ℝ f w (axis i)) := by
      funext w
      rw [fderiv_neg];rfl
    simp_rw [H,fderiv_neg,ContinuousLinearMap.neg_apply,Finset.sum_neg_distrib]
    rfl
  have h:=circleMean_lower hf.neg x hk hR hsmall (f:= -f) (fun t ht θ=>by
    rw [hneg]
    change 0≤-(planarLaplacian f (circlePoint x t θ))+k^2*(-f (circlePoint x t θ))
    linarith [hP t ht θ]) r hr
  unfold circleMean at h
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,neg_div] at h
  unfold circleMean
  linarith

#print axioms circleW_deriv
#print axioms circleMean_lower
#print axioms circleMean_exact
end SemidiskPhysical
