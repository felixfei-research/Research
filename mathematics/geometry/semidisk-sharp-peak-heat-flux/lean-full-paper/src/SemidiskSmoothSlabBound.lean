import SemidiskSmoothMaximum
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem smooth_slab_bound {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f)
    {lam M:ℝ} (hLam:0≤lam) (hM:0≤M) (hfn:∀ z,0≤f z) (hfM:∀ z,f z≤M)
    (hP:∀ z,0≤planarLaplacian f z+lam*f z)
    (L:Point→L[ℝ]ℝ) (hL:‖L‖=1) (p:Point) {D ε:ℝ} (hD:0<D) (hε:0<ε)
    (hs:∀ z,f z≠0→ -ε<affineCoord L p z ∧ affineCoord L p z<D+ε)
    (x:Point) (hx:affineCoord L p x∈Icc (-ε) (D+ε)) :
    f x≤slabBarrier L p D ε (lam*M+1) x := by
  let A:=lam*M+1
  have hA:0<A:=by dsimp [A];positivity
  let b:=slabBarrier L p D ε A
  have hb:ContDiff ℝ ∞ b:=slabBarrier_smooth L p D ε A
  let F:Point→ℝ:=f+fun z=>(-1:ℝ)*b z
  have hF:ContDiff ℝ ∞ F:=hf.add (contDiff_const.mul hb)
  have hbn(z:Point) (hz:affineCoord L p z∈Icc (-ε) (D+ε)):0≤b z := by
    unfold b slabBarrier
    exact mul_nonneg (mul_nonneg hA.le (by linarith [hz.1])) (by linarith [hz.2])
  have hLap(z:Point):0<planarLaplacian F z := by
    dsimp [F]
    rw [lap_add hf (contDiff_const.mul hb),lap_const_mul _ hb]
    change 0<planarLaplacian f z+(-1)*planarLaplacian (slabBarrier L p D ε A) z
    rw [slabBarrier_lap]
    have h1:=affineEnergy_nonzero hL
    have h2:=mul_le_mul_of_nonneg_left h1 hA.le
    have h3:=mul_le_mul_of_nonneg_left (hfM z) hLam
    dsimp [A] at h2
    linarith [hP z]
  by_contra! hbad
  have hFx:0<F x:=by change 0<f x+(-1:ℝ)*b x;change b x<f x at hbad;linarith
  have hfx:f x≠0:=by intro H;change 0<f x+(-1:ℝ)*b x at hFx;rw [H] at hFx;linarith [hbn x hx]
  obtain ⟨R,hR⟩:=hc.isBounded.subset_closedBall (0:Point)
  let K:=closedBall (0:Point) (|R|+1) ∩ (affineCoord L p) ⁻¹' Icc (-ε) (D+ε)
  have hK:IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage (affineCoord_smooth L p).continuous)
  have hS(z:Point) (hz:f z≠0):z∈ball (0:Point) (|R|+1) := by
    have H:=hR (subset_tsupport f hz)
    rw [mem_ball,mem_closedBall] at *;linarith [le_abs_self R]
  have hxK:x∈K:=⟨ball_subset_closedBall (hS x hfx),hx⟩
  obtain ⟨z,hz,hmax⟩:=hK.exists_isMaxOn ⟨x,hxK⟩ hF.continuous.continuousOn
  have hFz:0<F z:=hFx.trans_le (hmax hxK)
  have hFz0:f z≠0:=by intro H;change 0<f z+(-1:ℝ)*b z at hFz;rw [H] at hFz;linarith [hbn z hz.2]
  have hzS:=hs z hFz0
  have hN:K∈𝓝 z := by
    have h1:closedBall (0:Point) (|R|+1)∈𝓝 z := mem_of_superset (isOpen_ball.mem_nhds (hS z hFz0)) ball_subset_closedBall
    have h2:(affineCoord L p) ⁻¹' Icc (-ε) (D+ε)∈𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage (affineCoord_smooth L p).continuous).mem_nhds hzS) (preimage_mono Ioo_subset_Icc_self)
    exact inter_mem h1 h2
  exact (not_lt_of_ge (smooth_local_max_lap_nonpos hF (hmax.isLocalMax hN))) (hLap z)

#print axioms smooth_slab_bound
end SemidiskPhysical
