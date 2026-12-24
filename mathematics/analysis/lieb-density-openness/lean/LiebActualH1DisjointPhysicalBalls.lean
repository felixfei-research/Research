import LiebActualH1SphereNormalization

/-! An arbitrary nonempty open physical domain contains countably
many pairwise disjoint positive-radius balls, with a concrete
geometric sequence of centers and radii in one coordinate. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)

theorem actual_constant_coordinate_direction_norm :
    ‖(fun _ : Fin (d+1)=>(1:ℝ))‖=1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    simp
  · have h:=norm_le_pi_norm (fun _ : Fin (d+1)=>(1:ℝ)) 0
    simpa using h

def actualPhysicalBallCenter (x:E) (r:ℝ) (n:ℕ) : E :=
  x+(r/2*(1/2:ℝ)^n) • (fun _ : Fin (d+1)=>(1:ℝ))

def actualPhysicalBallRadius (r:ℝ) (n:ℕ) := r/16*(1/2:ℝ)^n

theorem actual_physical_ball_center_dist (x:E) (r:ℝ) (hr:0<r) (n:ℕ) :
    dist (actualPhysicalBallCenter x r n) x=r/2*(1/2:ℝ)^n := by
  rw [dist_eq_norm,actualPhysicalBallCenter,add_sub_cancel_left,norm_smul,
    actual_constant_coordinate_direction_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one]

theorem actual_physical_ball_center_pair_dist (x:E) (r:ℝ) (hr:0<r) (n k:ℕ) (hn:n<k) :
    dist (actualPhysicalBallCenter x r n) (actualPhysicalBallCenter x r k)≥actualPhysicalBallRadius r n+actualPhysicalBallRadius r k := by
  have hpow: (1/2:ℝ)^k≤(1/2:ℝ)^(n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hpow
  have hN:0<(1/2:ℝ)^n:=by positivity
  have hK:0<(1/2:ℝ)^k:=by positivity
  unfold actualPhysicalBallCenter
  rw [dist_eq_norm,add_sub_add_left_eq_sub,
    ←sub_smul,norm_smul,actual_constant_coordinate_direction_norm,Real.norm_eq_abs,abs_of_nonneg (by nlinarith only [hpow,hN,hK,hr]),mul_one]
  unfold actualPhysicalBallRadius
  nlinarith only [mul_le_mul_of_nonneg_left hpow hr.le,mul_nonneg hr.le hN.le]

theorem actual_open_physical_disjoint_balls (Ω:Set E) (hΩ:IsOpen Ω) (hne:Ω.Nonempty) :
    ∃ c:ℕ→E,∃ r:ℕ→ℝ,(∀ n,0<r n ∧ ball (c n) (r n)⊆Ω) ∧
      ∀ n k,n≠k→Disjoint (ball (c n) (r n)) (ball (c k) (r k)) := by
  obtain ⟨x,hx⟩:=hne
  obtain ⟨R,hR,hBall⟩:=Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let c:=actualPhysicalBallCenter x R
  let r:=actualPhysicalBallRadius R
  have hsub n : ball (c n) (r n)⊆Ω := by
    apply (Metric.ball_subset_ball' ?_).trans hBall
    rw [actual_physical_ball_center_dist x R hR n]
    have hN : (1/2:ℝ)^n≤1 := by simpa only [pow_zero] using (pow_le_pow_of_le_one (a:=(1/2:ℝ)) (by norm_num) (by norm_num) (Nat.zero_le n))
    unfold r actualPhysicalBallRadius
    nlinarith only [mul_le_mul_of_nonneg_left hN hR.le,hR]
  refine ⟨c,r,fun n=>⟨by unfold r actualPhysicalBallRadius; positivity,hsub n⟩,?_⟩
  intro n k hnk
  have hdist : r n+r k≤dist (c n) (c k) := by
    rcases lt_or_gt_of_ne hnk with h|h
    · exact actual_physical_ball_center_pair_dist x R hR n k h
    · rw [dist_comm,add_comm]
      exact actual_physical_ball_center_pair_dist x R hR k n h
  exact (Metric.ball_disjoint_closedBall hdist).mono_right Metric.ball_subset_closedBall

#print axioms actual_constant_coordinate_direction_norm
#print axioms actual_physical_ball_center_dist
#print axioms actual_physical_ball_center_pair_dist
#print axioms actual_open_physical_disjoint_balls
end LiebFiniteSpinSewing
