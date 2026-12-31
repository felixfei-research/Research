import SemidiskSlabPolynomial
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected VirasoroDistance
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

def euclideanSquare (x z:Point):ℝ := (z.1-x.1)^2+(z.2-x.2)^2

theorem euclideanSquare_smooth (x:Point):ContDiff ℝ ∞ (euclideanSquare x) := by unfold euclideanSquare;fun_prop

theorem euclideanSquare_lap (x z:Point):planarLaplacian (euclideanSquare x) z=4 := by
  let L:Point→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let M:Point→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
  have hE:euclideanSquare x=slabBarrier L x 0 0 (-1)+slabBarrier M x 0 0 (-1) := by
    funext y
    change (y.1-x.1)^2+(y.2-x.2)^2=
      (-1:ℝ)*((y.1-x.1)+0)*(0+0-(y.1-x.1))+(-1:ℝ)*((y.2-x.2)+0)*(0+0-(y.2-x.2))
    ring
  rw [hE,lap_add (slabBarrier_smooth _ _ _ _ _) (slabBarrier_smooth _ _ _ _ _),slabBarrier_lap,slabBarrier_lap]
  norm_num [affineEnergy,L,M]

theorem euclideanSquare_circle (x:Point) (r θ:ℝ):euclideanSquare x (circlePoint x r θ)=r^2 := by
  unfold euclideanSquare circlePoint circleE
  change (x.1+r*Real.cos θ-x.1)^2+(x.2+r*Real.sin θ-x.2)^2=_
  linear_combination r^2*(Real.sin_sq_add_cos_sq θ)

theorem smooth_local_max_lap_nonpos {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) {x:Point}
    (hmax:IsLocalMax f x) : planarLaplacian f x≤0 := by
  by_contra! H
  let δ:=planarLaplacian f x/8
  have hδ:0<δ:=by dsimp [δ];positivity
  let g:Point→ℝ:=f+fun z=>(-δ)*euclideanSquare x z
  have hg:ContDiff ℝ ∞ g:=hf.add (contDiff_const.mul (euclideanSquare_smooth x))
  have hL(z:Point):planarLaplacian g z=planarLaplacian f z-4*δ := by
    dsimp [g]
    rw [lap_add hf (contDiff_const.mul (euclideanSquare_smooth x)),lap_const_mul _ (euclideanSquare_smooth x),euclideanSquare_lap]
    ring
  have hcont:Continuous (planarLaplacian g) := by
    unfold planarLaplacian
    exact continuous_finset_sum _ (fun i _=>(contDiff_partial (contDiff_partial hg i) i).continuous)
  have hpos:0<planarLaplacian g x := by rw [hL];dsimp [δ];linarith
  have hN:∀ᶠ y in 𝓝 x,0<planarLaplacian g y:=hcont.continuousAt.eventually (eventually_gt_nhds hpos)
  have hN2:∀ᶠ y in 𝓝 x,f y≤f x:=hmax
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.mp (hN.and hN2)
  let R:=ε/2
  have hR:0<R:=by dsimp [R];positivity
  have hP(r:ℝ) (hr:r∈Icc (0:ℝ) R) (θ:ℝ):0≤planarLaplacian g (circlePoint x r θ)+(0:ℝ)^2*g (circlePoint x r θ) := by
    have hs:=circlePoint_in_ball x hr θ
    have hs':circlePoint x r θ∈ball x ε:=closedBall_subset_ball (by dsimp [R];linarith) hs
    have hh:0<planarLaplacian g (circlePoint x r θ):=(hB hs').1
    simpa using hh.le
  have Hmean:=circleMean_lower hg x (k:=0) (R:=R) (by norm_num) hR (by norm_num) hP R ⟨hR.le,le_rfl⟩
  have hg0:g x=f x:=by simp [g,euclideanSquare]
  rw [hg0,show scaledJ0 0 R=1 by simp [scaledJ0,j0_zero],mul_one] at Hmean
  have hT:0<turn:=by unfold turn;positivity
  have hUpper(θ:ℝ):g (circlePoint x R θ)≤f x-δ*R^2 := by
    have hs:=circlePoint_in_ball x (show R∈Icc (0:ℝ) R from ⟨hR.le,le_rfl⟩) θ
    have hs':circlePoint x R θ∈ball x ε:=closedBall_subset_ball (by dsimp [R];linarith) hs
    have hh:f (circlePoint x R θ)≤f x:=(hB hs').2
    change f (circlePoint x R θ)+(-δ)*euclideanSquare x (circlePoint x R θ)≤_
    rw [euclideanSquare_circle]
    linarith
  have hC:Continuous (fun θ=>g (circlePoint x R θ)):=hg.continuous.comp (by unfold circlePoint;exact continuous_const.add (continuous_const.smul circleE_smooth.continuous))
  have hI:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=turn) hT.le (hC.intervalIntegrable _ _) intervalIntegrable_const (fun θ _=>hUpper θ)
  have hU:circleMean g x R≤f x-δ*R^2 := by
    unfold circleMean
    apply (div_le_iff₀ hT).mpr
    simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hI
  nlinarith [mul_pos hδ (sq_pos_of_pos hR)]

#print axioms euclideanSquare_lap
#print axioms smooth_local_max_lap_nonpos
end SemidiskPhysical
