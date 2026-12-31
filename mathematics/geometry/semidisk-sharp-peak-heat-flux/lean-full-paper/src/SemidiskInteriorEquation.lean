import SemidiskInteriorRepresentative
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem lap_congr_nhds {f g:Point→ℝ} {x:Point} (h:f=ᶠ[𝓝 x] g) :
    planarLaplacian f x=planarLaplacian g x := by
  unfold planarLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  have hh : (fun z=>fderiv ℝ f z (axis i))=ᶠ[𝓝 x] (fun z=>fderiv ℝ g z (axis i)) := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  rw [hh.fderiv_eq]

theorem lap_const_mul (c:ℝ) {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (x:Point) :
    planarLaplacian (fun z=>c*f z) x=c*planarLaplacian f x := by
  unfold planarLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h1:(fun z=>fderiv ℝ (fun w=>c*f w) z (axis i))=(fun z=>c*fderiv ℝ f z (axis i)) := by
    funext z
    rw [fderiv_const_mul (hf.differentiable (by simp)).differentiableAt]
    rfl
  rw [h1,fderiv_const_mul ((contDiff_partial hf i).differentiable (by simp)).differentiableAt]
  rfl

theorem lap_add {f g:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (x:Point) :
    planarLaplacian (f+g) x=planarLaplacian f x+planarLaplacian g x := by
  unfold planarLaplacian
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h1:(fun z=>fderiv ℝ (f+g) z (axis i))=(fun z=>fderiv ℝ f z (axis i))+(fun z=>fderiv ℝ g z (axis i)) := by
    funext z
    rw [fderiv_add (hf.differentiable (by simp)).differentiableAt (hg.differentiable (by simp)).differentiableAt]
    rfl
  rw [h1,fderiv_add ((contDiff_partial hf i).differentiable (by simp)).differentiableAt ((contDiff_partial hg i).differentiable (by simp)).differentiableAt]
  rfl

theorem interiorRep_equation {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) {x:Point} (hx:x∈Ω) :
    planarLaplacian (interiorRep u) x+firstLambda Ω*interiorRep u x=0 := by
  obtain ⟨R,hR,hsmall,hB⟩:=interiorRep_radius ho hx
  let f:=smoothConvolution (radialKernel R) (mass Ω u)
  let c:=radialFactor (groundFrequency Ω) R
  have hc:0<c:=radialFactor_pos (Real.sqrt_nonneg _) hR hsmall
  have hf:ContDiff ℝ ∞ f:=smoothConvolution_smooth (radialKernel_smooth R) (radialKernel_compact hR) ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))
  have he:interiorRep u=ᶠ[𝓝 x] (fun y=>c⁻¹*f y) := by
    filter_upwards [Metric.ball_mem_nhds x hR] with y hy
    have hY:closedBall y (2*R)⊆Ω := by
      intro z hz
      apply hB
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hy
      exact (dist_triangle z y x).trans (by linarith)
    rw [interiorRep_local_mean ho hb hn u hu y hR hsmall hY]
    change f y/c=c⁻¹*f y
    ring
  have hP:planarLaplacian f x+firstLambda Ω*f x=0 := by
    dsimp [f]
    rw [smoothConvolution_helmholtz (radialKernel_smooth R) (radialKernel_compact hR)
      ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))]
    exact weakGround_distribution u hu _ (reflect_test_smooth (radialKernel_smooth R) x)
      (reflect_test_support (radialKernel_compact hR) x)
      ((reflect_test_tsupport (radialKernel_tsupport hR) x).trans ((closedBall_subset_closedBall (by linarith)).trans hB))
  rw [lap_congr_nhds he,lap_const_mul _ hf,he.eq_of_nhds]
  change c⁻¹*planarLaplacian f x+firstLambda Ω*(c⁻¹*f x)=0
  linear_combination c⁻¹*hP

#print axioms lap_congr_nhds
#print axioms lap_const_mul
#print axioms lap_add
#print axioms interiorRep_equation
end SemidiskPhysical
