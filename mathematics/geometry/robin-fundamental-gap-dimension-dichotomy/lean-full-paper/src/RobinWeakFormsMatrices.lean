import RobinFiniteFormUniform
import RobinHausdorffTraceStrong
import RobinAmbientLinearMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem ambient_embed_inner (D A : Region dim) (hDA : D.carrier⊆A.carrier) (x y : BulkL2 D.carrier) :
    ⟪ambientEmbed D A x,ambientEmbed D A y⟫_ℝ=⟪x,y⟫_ℝ := by
  have H := ambient_embed_norm D A hDA (x-y)
  rw [ambient_embed_sub] at H
  have H' := congrArg (fun t:ℝ=>t^2) H
  change ‖ambientEmbed D A x-ambientEmbed D A y‖^2=‖x-y‖^2 at H'
  rw [norm_sub_sq_real,norm_sub_sq_real,ambient_embed_norm D A hDA x,ambient_embed_norm D A hDA y] at H'
  linarith

theorem smooth_trace_inner (K : CenteredRegion dim) {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ⟪H1Trace K (H1SmoothValue K.region f hf),H1Trace K (H1SmoothValue K.region g hg)⟫_ℝ=
      ∫ z,f z*g z ∂surfaceMeasure K := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [H1_smooth_trace_ae K f hf,H1_smooth_trace_ae K g hg] with x hx hy
  rw [hx,hy]
  first | rfl | exact mul_comm _ _ | simp [RCLike.inner_apply, mul_comm]
theorem hausdorff_smooth_trace_inner (D : ℕ→Region dim) (K : Region dim) {c : Point dim} {r R : ℝ}
    (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Tendsto (fun n=>⟪H1Trace (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (H1SmoothValue (D n) f hf),
      H1Trace (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (H1SmoothValue (D n) g hg)⟫_ℝ) atTop
      (𝓝 ⟪H1Trace (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) (H1SmoothValue K f hf),
        H1Trace (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) (H1SmoothValue K g hg)⟫_ℝ) := by
  have he (n : ℕ) := smooth_trace_inner (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) hf hg
  have he₀ := smooth_trace_inner (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) hf hg
  simp_rw [he]
  rw [he₀]
  exact hausdorff_surface_integral_continuous D K hr hR hb hb₀ hRadius hRadius₀ h _ (hf.continuous.mul hg.continuous)
#print axioms ambient_embed_inner
#print axioms smooth_trace_inner
#print axioms hausdorff_smooth_trace_inner
end RobinFull
