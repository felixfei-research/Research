import RobinAlignedGapFlatSequence

import RobinBoundedThinGeometry
import RobinSolidBodyExtraction
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem planar_cart_norm_sq (x y : ℝ) : ‖planeCart x y‖^2=x^2+y^2 := by
  have H:=planeCart_dist_sq x y 0 0
  rwa [show planeCart 0 0=(0:Point 2) from planeCart_reconstruct 0,dist_zero_right,sub_zero,sub_zero] at H
theorem bounded_thin_region_ambient (K : DiameterAlignedBody) :
    (boundedThinRegion K).carrier⊆planarAmbientTwo.carrier := by
  intro z hz
  have ⟨hx,hy⟩:=bounded_thin_region_box K hz
  have he : ‖z‖^2=(euclideanX z)^2+(euclideanY z)^2 := by
    conv_lhs => rw [←planeCart_reconstruct z]
    exact planar_cart_norm_sq _ _
  have H1:=pow_le_pow_left₀ hx.1.le hx.2.le 2
  have H2:=pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at H2
  change dist z (0:Point 2)<2
  rw [dist_zero_right]
  nlinarith [norm_nonneg z]
theorem bounded_thin_center_bounded (K : DiameterAlignedBody) :
    boundedThinCenter K∈closedBall (0:Point 2) 2 := by
  have hy:=bounded_thin_center_height K
  have hX : euclideanX (boundedThinCenter K)=1/2:=rfl
  have he : ‖boundedThinCenter K‖^2=(euclideanX (boundedThinCenter K))^2+(euclideanY (boundedThinCenter K))^2 := by
    conv_lhs => rw [←planeCart_reconstruct (boundedThinCenter K)]
    exact planar_cart_norm_sq _ _
  rw [hX] at he
  have H:=pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at H
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg (boundedThinCenter K)]
theorem bounded_thin_solid_subsequence (K : ℕ→DiameterAlignedBody) :
    ∃ (J : Region 2) (c : Point 2) (φ : ℕ→ℕ),StrictMono φ ∧
      ball c (1/256:ℝ)⊆J.carrier ∧ J.carrier⊆planarAmbientTwo.carrier ∧
      (∀ n,ball c (1/256:ℝ)⊆(boundedThinRegion (K (φ n))).carrier) ∧
      Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (K (φ n))).carrier) (closure J.carrier)) atTop (𝓝 0) := by
  obtain ⟨c,hc,ψ,hψ,hLim⟩:=(isCompact_closedBall (0:Point 2) 2).tendsto_subseq
    (fun n=>bounded_thin_center_bounded (K n))
  have H : ∀ᶠ n in atTop,dist (boundedThinCenter (K (ψ n))) c<1/256 :=
    (Metric.tendsto_nhds.mp hLim) _ (by norm_num)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  let θ:=fun n=>ψ (n+N)
  have hθ : StrictMono θ:=hψ.comp (fun a b hab=>Nat.add_lt_add_right hab N)
  let D:=fun n=>boundedThinRegion (K (θ n))
  have hB (n : ℕ) : ball c (1/256:ℝ)⊆(D n).carrier := by
    intro z hz
    apply bounded_thin_uniform_ball (K (θ n))
    change dist z (boundedThinCenter (K (θ n)))<1/128
    have H:=hN (n+N) (by omega)
    rw [dist_comm] at H
    exact (dist_triangle z c _).trans_lt (by linarith [mem_ball.mp hz,H])
  obtain ⟨J,hJ,hA,φ,hφ,hHaus⟩:=solid_body_subsequence planarAmbientTwo D
    (fun n=>bounded_thin_region_ambient _) (show 0<(1/256:ℝ) by norm_num) hB
  exact ⟨J,c,θ∘φ,hθ.comp hφ,hJ,hA,fun n=>hB (φ n),hHaus⟩
#print axioms planar_cart_norm_sq
#print axioms bounded_thin_region_ambient
#print axioms bounded_thin_center_bounded
#print axioms bounded_thin_solid_subsequence
end RobinFull
