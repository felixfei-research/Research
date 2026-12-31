import SemidiskMollifyUniform
import SteklovL2FatouStrong
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem mollify_L2_limit (m:PlaneMass) :
    Tendsto (fun n=>(mollify_memLp (absDelta n) (absDelta_pos n) m (Lp.memLp m)).toLp
      (mollify (absDelta n) (absDelta_pos n) m)) atTop (𝓝 m) := by
  have H:=SharpSteklov.steklov_L2_ae_contract_strong volume m
    (fun n=>mollify (absDelta n) (absDelta_pos n) m) (Lp.memLp m)
    (fun n=>mollify_memLp (absDelta n) (absDelta_pos n) m (Lp.memLp m))
    (mollify_ae_limit m (Lp.memLp m)) (fun n=>mollify_norm_bound (absDelta n) (absDelta_pos n) m (Lp.memLp m))
  simpa [Lp.toLp_coeFn] using H

def shiftedKernelLp {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K) (x:Point):PlaneMass :=
  ((reflect_test_smooth hK x).continuous.memLp_of_hasCompactSupport (reflect_test_support hc x)).toLp (fun y=>K (x-y))

theorem convolution_inner {K f:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K) (hf:MemLp f 2 volume) (x:Point) :
    smoothConvolution K f x=⟪shiftedKernelLp hK hc x,hf.toLp f⟫_ℝ := by
  rw [smoothConvolution_apply,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,((reflect_test_smooth hK x).continuous.memLp_of_hasCompactSupport (reflect_test_support hc x)).coeFn_toLp] with y hy hb
  change shiftedKernelLp hK hc x y=_ at hb
  rw [hy,hb];rfl

theorem mollify_radial_limit (m:PlaneMass) (R:ℝ) (hR:0<R) (x:Point) :
    Tendsto (fun n=>smoothConvolution (radialKernel R) (mollify (absDelta n) (absDelta_pos n) m) x)
      atTop (𝓝 (smoothConvolution (radialKernel R) m x)) := by
  simp_rw [convolution_inner (radialKernel_smooth R) (radialKernel_compact hR)
    (mollify_memLp _ _ m (Lp.memLp m))]
  rw [convolution_inner (radialKernel_smooth R) (radialKernel_compact hR) (Lp.memLp m),Lp.toLp_coeFn]
  exact (innerSL ℝ (shiftedKernelLp (radialKernel_smooth R) (radialKernel_compact hR) x)).continuous.continuousAt.tendsto.comp (mollify_L2_limit m)

theorem circlePoint_in_ball (x:Point) {R r:ℝ} (hr:r∈Icc (0:ℝ) R) (θ:ℝ) :
    circlePoint x r θ∈closedBall x R := by
  rw [Metric.mem_closedBall,dist_eq_norm,circlePoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
  have h:‖circleE θ‖≤1 := by
    unfold circleE
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨Real.abs_cos_le_one _,Real.abs_sin_le_one _⟩
  exact (mul_le_of_le_one_right hr.1 h).trans hr.2

theorem mollify_local_mean {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) (x:Point) {R:ℝ} (hR:0<R)
    (hsmall:groundFrequency Ω*R≤1) (hB:closedBall x (2*R)⊆Ω) :
    Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) (mass Ω u) x) atTop
      (𝓝 (smoothConvolution (radialKernel R) (mass Ω u) x/radialFactor (groundFrequency Ω) R)) := by
  let k:=groundFrequency Ω
  let m:=mass Ω u
  have hF:0<radialFactor k R:=radialFactor_pos (Real.sqrt_nonneg _) hR hsmall
  have hL:=mollify_radial_limit m R hR x
  have hD := hL.div_const (radialFactor k R)
  apply hD.congr'
  have hsmallε:∀ᶠ n :ℕ in atTop,absDelta n≤R:=(absDelta_tendsto.eventually (eventually_lt_nhds hR)).mono fun _ h=>h.le
  filter_upwards [hsmallε] with n hn'
  let f:=mollify (absDelta n) (absDelta_pos n) m
  have hf:ContDiff ℝ ∞ f:=mollify_ground_smooth u _ _
  have hP(r:ℝ) (hr:r∈Icc (0:ℝ) R) (θ:ℝ):planarLaplacian f (circlePoint x r θ)+k^2*f (circlePoint x r θ)=0 := by
    have hC:closedBall (circlePoint x r θ) (absDelta n)⊆Ω := by
      intro z hz
      apply hB
      rw [mem_closedBall] at hz ⊢
      have h1:=circlePoint_in_ball x hr θ
      rw [mem_closedBall] at h1
      exact (dist_triangle z (circlePoint x r θ) x).trans (by linarith)
    change planarLaplacian f (circlePoint x r θ)+groundFrequency Ω^2*f (circlePoint x r θ)=0
    rw [groundFrequency_sq ho hb hn]
    exact mollify_ground_solution u hu _ _ _ hC
  have H:=radial_readout_exact hf x (Real.sqrt_nonneg _) hR hsmall hP
  change smoothConvolution (radialKernel R) f x/radialFactor k R=f x
  rw [←H]
  field_simp [hF.ne']
  change radialFactor k R*f x=f x*radialFactor k R
  ring

#print axioms mollify_L2_limit
#print axioms mollify_local_mean
end SemidiskPhysical
