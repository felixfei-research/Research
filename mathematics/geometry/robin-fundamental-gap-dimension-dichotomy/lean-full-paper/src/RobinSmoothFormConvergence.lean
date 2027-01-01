import RobinHausdorffSurfaceIntegral
import RobinPhysicalTrial
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem smooth_H1_trace_norm_sq (K : CenteredRegion dim) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    ‖H1Trace K (H1SmoothValue K.region f hf)‖^2=∫ z,f z^2 ∂surfaceMeasure K := by
  rw [EndoConnected.endo_Lp_norm_sq]
  exact integral_congr_ae ((H1_smooth_trace_ae K f hf).mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz)

theorem hausdorff_smooth_trace_norm (D : ℕ→Region dim) (K : Region dim) {c : Point dim} {r R : ℝ}
    (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun n=>‖H1Trace (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim)
      (H1SmoothValue (D n) f hf)‖^2) atTop
      (𝓝 (‖H1Trace (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) (H1SmoothValue K f hf)‖^2)) := by
  have H := hausdorff_surface_integral_continuous D K hr hR hb hb₀ hRadius hRadius₀ h _ (hf.continuous.pow 2)
  have he : (fun n=>‖H1Trace (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim)
      (H1SmoothValue (D n) f hf)‖^2)=
    (fun n=>∫ z,f z^2 ∂surfaceMeasure (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim)) :=
    funext fun n=>smooth_H1_trace_norm_sq _ hf
  have he₀ : ‖H1Trace (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) (H1SmoothValue K f hf)‖^2=
      ∫ z,f z^2 ∂surfaceMeasure (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) :=
    smooth_H1_trace_norm_sq _ hf
  rw [he,he₀]
  exact H
#print axioms smooth_H1_trace_norm_sq
#print axioms hausdorff_smooth_trace_norm
end RobinFull
