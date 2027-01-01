import RobinLocalPDEEquation
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
open SemidiskPhysical EndoConnected
set_option maxHeartbeats 2500000

theorem robin_planar_convolution_equation_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) {ε : ℝ} (hε : 0<ε)
    (x : ℝ×ℝ) (hx : closedBall x ε⊆planarRegion K.region) :
    planarLaplacian (mollify ε hε (planarZeroMass K.region u)) x =
      -lam * mollify ε hε (planarZeroMass K.region u) x := by
  let f := planarZeroMass K.region u
  let k := mollKernel ε hε
  have hk := mollKernel_smooth ε hε
  have hkc := mollKernel_compact ε hε
  have hf : LocallyIntegrable f volume := (planar_zero_memLp K.region u).locallyIntegrable (by norm_num)
  have ht := planar_weak_helmholtz_local K hu (reflect_test_smooth hk x) (reflect_test_support hkc x)
    ((reflect_test_tsupport (mollKernel_tsupport ε hε) x).trans hx)
  change planarLaplacian (smoothConvolution k f) x = -lam*smoothConvolution k f x
  rw [smoothConvolution_lap hk hkc hf,smoothConvolution_apply]
  simp_rw [reflect_test_lap hk x] at ht
  simpa only [f,k,mul_comm] using ht

theorem robin_planar_local_mean_local (K : CenteredRegion 2) {lam : ℝ} {u : H1 K.region}
    (hu : LocalInteriorEigen K lam u) (hlam : 0≤lam) (x : ℝ×ℝ) {R : ℝ}
    (hR : 0<R) (hsmall : Real.sqrt lam*R≤1) (hB : closedBall x (2*R)⊆planarRegion K.region) :
    Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (planarMassLp K.region u) x) atTop
      (𝓝 (smoothConvolution (radialKernel R) (planarMassLp K.region u) x/radialFactor (Real.sqrt lam) R)) := by
  let k:=Real.sqrt lam
  let m:=planarMassLp K.region u
  have hF:0<radialFactor k R:=radialFactor_pos (Real.sqrt_nonneg _) hR hsmall
  have hL:=mollify_radial_limit m R hR x
  have hD := hL.div_const (radialFactor k R)
  apply hD.congr'
  have hsmallε:∀ᶠ n :ℕ in atTop,absDelta n≤R:=(absDelta_tendsto.eventually (eventually_lt_nhds hR)).mono fun _ h=>h.le
  filter_upwards [hsmallε] with n hn'
  let f:=mollify (absDelta n) (absDelta_pos n) m
  have hf:ContDiff ℝ ∞ f:=smoothConvolution_smooth (mollKernel_smooth _ _) (mollKernel_compact _ _)
    ((Lp.memLp m).locallyIntegrable (by norm_num))
  have hfEq : f = mollify (absDelta n) (absDelta_pos n) (planarZeroMass K.region u) :=
    convolution_ae_congr (planar_mass_lp_ae K.region u) _
  have hP(r:ℝ) (hr:r∈Icc (0:ℝ) R) (θ:ℝ):planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ)=0 := by
    have hC:closedBall (circlePoint x r θ) (absDelta n)⊆planarRegion K.region := by
      intro z hz
      apply hB
      rw [mem_closedBall] at hz ⊢
      have h1:=circlePoint_in_ball x hr θ
      rw [mem_closedBall] at h1
      exact (dist_triangle z (circlePoint x r θ) x).trans (by linarith)
    rw [hfEq,show k^2=lam from Real.sq_sqrt hlam,robin_planar_convolution_equation_local K hu (absDelta_pos n) _ hC]
    ring
  have H:=radial_readout_exact hf x (Real.sqrt_nonneg _) hR hsmall hP
  change smoothConvolution (radialKernel R) f x/radialFactor k R=f x
  rw [←H]
  field_simp [hF.ne']
  ring

#print axioms robin_planar_convolution_equation_local
#print axioms robin_planar_local_mean_local
end RobinFull
