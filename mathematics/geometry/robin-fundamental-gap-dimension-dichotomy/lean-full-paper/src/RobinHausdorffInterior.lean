import RobinConvexNearBall
import RobinGaugeLevelNull
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem region_near_closure (D K : Region dim) {ε : ℝ}
    (h : hausdorffDist (closure D.carrier) (closure K.carrier)<ε) :
    ∀ z∈closure D.carrier,∃ y∈closure K.carrier,dist z y<ε := by
  intro z hz
  have hFin := hausdorffEdist_ne_top_of_nonempty_of_bounded D.nonempty.closure K.nonempty.closure
    D.compactClosure.isBounded K.compactClosure.isBounded
  exact exists_dist_lt_of_hausdorffDist_lt hz h hFin

theorem region_hausdorff_ball (D K : Region dim) {c : Point dim} {r ε : ℝ} (hε : 0<ε)
    (hball : ball c r⊆D.carrier)
    (h : hausdorffDist (closure D.carrier) (closure K.carrier)<ε) :
    ball c (r-ε)⊆K.carrier := by
  have H := convex_near_ball (closure D.carrier) (closure K.carrier) K.compactClosure K.convex.closure
    K.nonempty.closure hε (hball.trans subset_closure) (region_near_closure D K h)
  rwa [K.interiorClosure] at H

theorem region_hausdorff_compact_inside (D : ℕ→Region dim) (K : Region dim)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (C : Set (Point dim)) (hC : IsCompact C) (hCK : C⊆K.carrier) :
    ∀ᶠ n in atTop,C⊆(D n).carrier := by
  obtain ⟨r,hr,hR⟩ := hC.exists_cthickening_subset_open K.open_carrier hCK
  have H := h.eventually_lt_const (show 0<r/2 by positivity)
  filter_upwards [H] with n hn
  intro z hz
  have hb : ball z r⊆K.carrier := (ball_subset_closedBall.trans (closedBall_subset_cthickening (show z∈C from hz) r)).trans hR
  have hball := region_hausdorff_ball K (D n) (show 0<r/2 by positivity) hb (by rwa [hausdorffDist_comm])
  exact hball (mem_ball_self (by linarith))
#print axioms region_near_closure
#print axioms region_hausdorff_ball
#print axioms region_hausdorff_compact_inside
end RobinFull
