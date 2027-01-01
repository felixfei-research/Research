import RobinUniformTraceH1
import RobinAmbientSmoothConvergence
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem trace_uniform_small (K : CenteredRegion dim) {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ball K.center r⊆K.region.carrier) (hRadius : ∀ z∈K.region.carrier,‖z-K.center‖≤R)
    (u : H1 K.region) {δ : ℝ} (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ‖H1Trace K u‖^2 ≤ (uniformTraceA dim r R/δ)*‖massMap K.region.carrier u.val‖^2+
      (uniformTraceB dim r R*δ)*‖u‖^2 := by
  have H := uniform_trace_H1 K hr hR hb hRadius u δ hδ hδ2
  have hB : 0≤uniformTraceB dim r R*δ := by unfold uniformTraceB; positivity
  have hn := bulk_graph_norm_sq K.region.carrier u.val
  have hg : (∑ i : Fin dim, ‖partialMap K.region.carrier i u.val‖^2) ≤ ‖u‖^2 := by
    change _ ≤ ‖u.val‖^2
    rw [hn]
    linarith [sq_nonneg ‖massMap K.region.carrier u.val‖]
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left hg hB) _)

theorem trace_uniform_modulus {r R M ε : ℝ} (hr : 0<r) (hR : 0≤R) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ (K : CenteredRegion dim)
      (hb : ball K.center r⊆K.region.carrier) (hRadius : ∀ z∈K.region.carrier,‖z-K.center‖≤R)
      (u : H1 K.region), ‖u‖≤M → ‖massMap K.region.carrier u.val‖<η → ‖H1Trace K u‖<ε := by
  let B := uniformTraceB dim r R
  let A := uniformTraceA dim r R
  have hB : 0≤B := by dsimp [B,uniformTraceB]; positivity
  have hA : 0≤A := by dsimp [A,uniformTraceA]; positivity
  have hp : 0 < B*M^2+1 := by positivity
  let δ := min (1/2 : ℝ) (ε^2/(4*(B*M^2+1)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ2 : δ≤1/2 := min_le_left _ _
  have hδ3 : δ ≤ ε^2/(4*(B*M^2+1)) := min_le_right _ _
  have hq : 0 < A/δ+1 := by positivity
  let η := min 1 (ε^2/(4*(A/δ+1)))
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1 := min_le_left _ _
  have hη2 : η≤ε^2/(4*(A/δ+1)) := min_le_right _ _
  refine ⟨η,hη,?_⟩
  intro K hb hRadius u hu hm
  have hM : 0≤M := (norm_nonneg u).trans hu
  have H := trace_uniform_small K hr hR hb hRadius u hδ hδ2
  have hδ4 : δ*(4*(B*M^2+1))≤ε^2 := (le_div_iff₀ (by positivity)).mp hδ3
  have hη4 : η*(4*(A/δ+1))≤ε^2 := (le_div_iff₀ (by positivity)).mp hη2
  have hm2 : ‖massMap K.region.carrier u.val‖^2≤η := by
    have hn := norm_nonneg (massMap K.region.carrier u.val)
    nlinarith [mul_nonneg hn (sub_nonneg.mpr (le_trans hm.le hη1))]
  have hu2 : ‖u‖^2≤M^2 := by nlinarith [norm_nonneg u]
  have H1 := mul_le_mul_of_nonneg_left hm2 (div_nonneg hA hδ.le)
  have H2 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hB hδ.le)
  change ‖H1Trace K u‖^2 ≤ (A/δ)*‖massMap K.region.carrier u.val‖^2+(B*δ)*‖u‖^2 at H
  have hδ5 : B*δ*M^2 ≤ ε^2/4 := by nlinarith
  have hη5 : (A/δ)*η ≤ ε^2/4 := by nlinarith
  have ht := norm_nonneg (H1Trace K u)
  nlinarith
#print axioms trace_uniform_small
#print axioms trace_uniform_modulus
end RobinFull
