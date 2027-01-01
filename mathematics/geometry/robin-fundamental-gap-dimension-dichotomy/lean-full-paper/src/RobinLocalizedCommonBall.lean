import RobinLocalizedInnerBall
import RobinBoundedThinExtraction
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem localized_midpoint_bounded (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) :
    localizedMidpoint K β hβ∈closedBall (0:Point 2) 1 := by
  have hI:= (localized_core_spec K hβ (s:=0) (by norm_num)).1
  have H:=(localized_graphs_on_interval K hβ (a:=0) (b:=0) (fun s hs=>by
    have he:s=0:=by linarith [hs.1,hs.2]
    simpa [he] using hI)).2.2 0 (by norm_num)
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num : 0≤(1:ℝ))
  rw [localizedMidpoint,planar_cart_norm_sq]
  nlinarith [mul_nonneg (show 0≤1-(localizedRoof K β hβ 0+localizedFloor K β hβ 0)/2 by linarith [H.2.1,H.2.2.2])
    (show 0≤1+(localizedRoof K β hβ 0+localizedFloor K β hβ 0)/2 by linarith [H.1,H.2.2.1])]
theorem localized_common_ball_subseq (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (hLarge:∀ n,8≤(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n)) :
    ∃ c:Point 2,‖c‖≤1 ∧ ∃ φ:ℕ→ℕ,StrictMono φ ∧
      ∀ n,ball c (1/256:ℝ)⊆(localizedRegion (K (φ n)) (β (φ n)) (hβ (φ n))).carrier := by
  obtain ⟨c,hc,ψ,hψ,hLim⟩:=(isCompact_closedBall (0:Point 2) 1).tendsto_subseq
    (fun n=>localized_midpoint_bounded (K n) (hβ n))
  have H : ∀ᶠ n in atTop,dist (localizedMidpoint (K (ψ n)) (β (ψ n)) (hβ (ψ n))) c<1/256 :=
    (Metric.tendsto_nhds.mp hLim) _ (by norm_num)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  let θ:=fun n=>ψ (n+N)
  have hθ : StrictMono θ:=hψ.comp (fun a b hab=>Nat.add_lt_add_right hab N)
  refine ⟨c,by simpa only [mem_closedBall,dist_zero_right] using hc,θ,hθ,fun n z hz=>?_⟩
  apply localized_core_ball (K (θ n)) (hβ (θ n)) (hLarge (θ n))
  change dist z (localizedMidpoint (K (θ n)) (β (θ n)) (hβ (θ n)))<1/128
  have H:=hN (n+N) (by omega)
  rw [dist_comm] at H
  exact (dist_triangle z c _).trans_lt (by linarith [mem_ball.mp hz,H])
#print axioms localized_midpoint_bounded
#print axioms localized_common_ball_subseq
end RobinFull
