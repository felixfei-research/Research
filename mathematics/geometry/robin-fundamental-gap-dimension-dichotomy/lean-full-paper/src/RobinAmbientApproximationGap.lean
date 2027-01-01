import RobinAmbientApproximation
import RobinUniformDilationMargin
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 1200000
theorem ambient_approximation_gap (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R) (hball : ball c r⊆D.carrier)
    (hRadius : ∀ z∈D.carrier,‖z-c‖≤R)
    {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1) (hε : 0<ε) (hεr : ε≤(1-s)*r/2)
    (hεs : ε≤1-s) (u : H1 D) (M : ℝ) (hM : ‖u‖≤M) :
    dist (ambientEmbed D A (massMap D.carrier u.val))
      (ambientCut D A (dilationOp A (hDA (hball (mem_ball_self hr))) (show 0<s from by linarith) hs1
        (robinMollOp A ε hε (ambientEmbed D A (massMap D.carrier u.val))))) ≤
      (R+1)*Real.sqrt ((2:ℝ)^dim)*(1-s)*M := by
  have hc : c∈D.carrier := hball (mem_ball_self hr)
  have hs0 : 0<s := by linarith
  let T := dilationOp D hc hs0 hs1
  let Q := robinMollOp D ε hε
  let v := massMap D.carrier u.val
  have hM0 : 0≤M := (norm_nonneg _).trans hM
  have hs0p : 0≤1-s := by linarith
  have hG : (∑ i : Fin dim,‖partialMap D.carrier i u.val‖^2)≤M^2 := by
    have H := bulk_graph_norm_sq D.carrier u.val
    have H' : ‖u.val‖^2≤M^2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
    nlinarith only [H,H',sq_nonneg ‖massMap D.carrier u.val‖]
  have hmargin (z : Point dim) (hz : z∈closure D.carrier) : closedBall (dilation c s z) ε⊆D.carrier :=
    (closedBall_subset_closedBall hεr).trans (uniform_dilation_margin D hr hball (by linarith) hs1 z hz)
  have H1 := graph_dilation_gap D hc hR hRadius hs hs1 u
  have H2 := graph_mollify_gap D hc hs hs1 hε hmargin u
  change ‖v-T v‖^2≤_ at H1
  change ‖T v-T (Q v)‖^2≤_ at H2
  let C := Real.sqrt ((2:ℝ)^dim)
  have hC : 0≤C := Real.sqrt_nonneg _
  have hCs : C^2=(2:ℝ)^dim := Real.sq_sqrt (by positivity)
  have hN1 : ‖v-T v‖≤R*C*(1-s)*M := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ R^2*(2:ℝ)^dim*(1-s)^2*M^2 :=
        H1.trans (mul_le_mul_of_nonneg_left hG (by positivity))
      _ = _ := by rw [←hCs]; ring
  have hN2 : ‖T v-T (Q v)‖≤C*(1-s)*M := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (2:ℝ)^dim*ε^2*M^2 := H2.trans (mul_le_mul_of_nonneg_left hG (by positivity))
      _ ≤ (2:ℝ)^dim*(1-s)^2*M^2 := by gcongr
      _ = _ := by rw [←hCs]; ring
  have HE := ambient_approximation_eq D A hDA hc hs0 hs1 hε v
  rw [←HE,ambient_embed_dist D A hDA,dist_eq_norm]
  change ‖v-T (Q v)‖≤(R+1)*C*(1-s)*M
  have htri : ‖v-T (Q v)‖≤‖v-T v‖+‖T v-T (Q v)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact htri.trans (by nlinarith only [hN1,hN2])
#print axioms ambient_approximation_gap
end RobinFull
