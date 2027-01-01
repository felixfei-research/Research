import RobinSolidGapAllParameters
import RobinAlignedThickness
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
def alignedPhysicalGap (K : DiameterAlignedBody) (β : ℝ) :=
  robinEigenvalue (alignedRobinCentered K) β 1-robinEigenvalue (alignedRobinCentered K) β 0
theorem aligned_carrier_ball (K : DiameterAlignedBody) : K.carrier⊆closedBall (0:Point 2) 1 := by
  intro z hz
  rw [mem_closedBall,←show planeCart 0 0=(0:Point 2) from planeCart_reconstruct 0]
  exact K.diam_dist_bound hz K.left_point
def planarAmbientTwo : Region 2 :=
  ⟨ball 0 2,isOpen_ball,isBounded_ball,convex_ball _ _,⟨0,mem_ball_self (by norm_num)⟩⟩
theorem aligned_gap_solid_limit_impossible (K : ℕ→DiameterAlignedBody) (L : Set (Point 2))
    (hL : IsCompact L) (hcv : Convex ℝ L) (hLA : L⊆closedBall 0 1)
    (hS : (interior L).Nonempty)
    (h : Tendsto (fun n=>hausdorffDist (K n).carrier L) atTop (𝓝 0))
    (β : ℕ→ℝ) (hβ0 : ∀ n,0≤β n)
    (hGap : Tendsto (fun n=>alignedPhysicalGap (K n) (β n)) atTop (𝓝 0)) : False := by
  let J : Region 2:=⟨interior L,isOpen_interior,hL.isBounded.subset interior_subset,hcv.interior,hS⟩
  have hCl : closure J.carrier=L:= (hcv.closure_interior_eq_closure_of_nonempty_interior hS).trans hL.isClosed.closure_eq
  let D:=fun n=>alignedRobinRegion (K n)
  have hDA (n : ℕ) : (D n).carrier⊆planarAmbientTwo.carrier :=
    interior_subset.trans ((aligned_carrier_ball (K n)).trans (closedBall_subset_ball (by norm_num)))
  have hJA : J.carrier⊆planarAmbientTwo.carrier :=
    interior_subset.trans (hLA.trans (closedBall_subset_ball (by norm_num)))
  have hH : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure J.carrier)) atTop (𝓝 0) := by
    simp_rw [D,aligned_robin_closure,hCl]
    exact h
  obtain ⟨c,hc⟩:=J.nonempty
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (J.open_carrier.mem_nhds hc)
  have hbr : ball c (r/2)⊆J.carrier := (ball_subset_ball (by linarith)).trans hball
  have H := region_hausdorff_compact_inside D J hH (closedBall c (r/2))
    (isCompact_closedBall _ _) ((closedBall_subset_ball (by linarith)).trans hball)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  let E:=fun n=>D (n+N)
  have hb (n : ℕ) : ball c (r/2)⊆(E n).carrier :=
    ball_subset_closedBall.trans (hN (n+N) (by omega))
  have hC : ‖c‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hLA (interior_subset hc)
  have hRb (n : ℕ) (z : Point 2) (hz : z∈(E n).carrier) : ‖z-c‖≤2 := by
    have hZ : ‖z‖≤1:=by simpa [mem_closedBall,dist_zero_right] using aligned_carrier_ball (K (n+N)) (interior_subset hz)
    exact (norm_sub_le _ _).trans (by linarith)
  have hRJ (z : Point 2) (hz : z∈J.carrier) : ‖z-c‖≤2 := by
    have hZ : ‖z‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hLA (interior_subset hz)
    exact (norm_sub_le _ _).trans (by linarith)
  have hTop : Tendsto (fun n : ℕ=>n+N) atTop atTop:=tendsto_add_atTop_nat N
  have hNew := hH.comp hTop
  have hG := hGap.comp hTop
  have hEq (n k : ℕ) : robinEigenvalue (⟨E n,c,hb n (mem_ball_self (by positivity))⟩ : CenteredRegion 2) (β (n+N)) k=
      robinEigenvalue (alignedRobinCentered (K (n+N))) (β (n+N)) k :=
    robin_eigen_center_independent (E n) _ (alignedRobinCentered (K (n+N))).inside (by norm_num) (hβ0 _) k
  have hG' : Tendsto (fun n=>robinEigenvalue (⟨E n,c,hb n (mem_ball_self (by positivity))⟩ : CenteredRegion 2) (β (n+N)) 1-
      robinEigenvalue (⟨E n,c,hb n (mem_ball_self (by positivity))⟩ : CenteredRegion 2) (β (n+N)) 0) atTop (𝓝 0) := by
    simp_rw [hEq]
    exact hG
  exact robin_solid_gap_not_zero_all planarAmbientTwo E J (fun n=>hDA (n+N)) hJA (by positivity) (by norm_num) hb hbr hRb hRJ hNew
    (fun n=>hβ0 (n+N)) hG'
theorem aligned_gap_zero_thickness_subseq (K : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ0 : ∀ n,0≤β n) (hGap : Tendsto (fun n=>alignedPhysicalGap (K n) (β n)) atTop (𝓝 0)) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>alignedThickness (K (φ n))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hLn,hLA,φ,hφ,hLim⟩:=compact_subset_hausdorff_subsequence (closedBall (0:Point 2) 1)
    (isCompact_closedBall _ _) (fun n=>(K n).carrier) (fun n=>(K n).compact)
    (fun n=>⟨_,(K n).left_point⟩) (fun n=>aligned_carrier_ball (K n))
  have hCv:=compact_convex_hausdorff_limit (fun n=>(K (φ n)).carrier) L
    (fun n=>(K (φ n)).compact) (fun n=>⟨_,(K (φ n)).left_point⟩) (fun n=>(K (φ n)).convex) hL hLn hLim
  have hI : interior L=∅ := by
    by_contra H
    exact aligned_gap_solid_limit_impossible (K∘φ) L hL hCv hLA (Set.nonempty_iff_ne_empty.mpr H) hLim
      (β∘φ) (fun n=>hβ0 _) (hGap.comp hφ.tendsto_atTop)
  have hEnds:=hausdorff_common_subset (fun n=>(K (φ n)).carrier) L
    (fun n=>(K (φ n)).compact) (fun n=>⟨_,(K (φ n)).left_point⟩) hL hLn hLim
    (B:={planeCart 0 0,planeCart 1 0}) (fun n z hz=>by
      rcases hz with rfl|rfl
      · exact (K (φ n)).left_point
      · exact (K (φ n)).right_point)
  have hFlat:=planar_flat_limit_on_axis hCv (hEnds (by simp)) (hEnds (by simp)) hI
  exact ⟨φ,hφ,aligned_thickness_tendsto_flat (K∘φ) L hL hLn hFlat hLim⟩
#print axioms aligned_carrier_ball
#print axioms aligned_gap_solid_limit_impossible
#print axioms aligned_gap_zero_thickness_subseq
end RobinFull
