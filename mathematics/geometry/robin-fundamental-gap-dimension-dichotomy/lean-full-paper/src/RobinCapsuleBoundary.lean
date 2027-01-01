import RobinCapsuleMembership
import RobinSurfaceAllSupport
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Pointwise NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1600000
def capsuleClamp (D ε x:ℝ):ℝ:=max (-(D/2-ε)) (min x (D/2-ε))
def capsuleNormal (d:ℕ) (D ε:ℝ) (z:Ambient d):Ambient d:=ε⁻¹ • (z-onAxis d (capsuleClamp D ε (capsuleAxial d z)))
theorem capsule_clamp_spec (D ε x:ℝ) (hD:ε≤D/2):
    capsuleClamp D ε x∈Icc (-(D/2-ε)) (D/2-ε) ∧ |x-capsuleClamp D ε x|=capsuleAxialExcess D ε x := by
  let a:=D/2-ε
  have ha:0≤a:=by dsimp [a];linarith
  have ht:capsuleClamp D ε x∈Icc (-a) a:=⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  refine ⟨ht,?_⟩
  change |x-max (-a) (min x a)|=max 0 (|x|-a)
  rcases lt_trichotomy x (-a) with h|h|h
  · rw [min_eq_left (by linarith),max_eq_left h.le,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),max_eq_right (by linarith)];ring
  · rw [h];simp [ha,abs_of_nonneg ha]
  · by_cases hx:x≤a
    · rw [min_eq_left hx,max_eq_right h.le,sub_self,abs_zero,max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h.le,hx⟩))]
    · rw [min_eq_right (le_of_not_ge hx),max_eq_right (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),max_eq_right (by linarith)]
theorem capsule_normal_frontier (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {z:Ambient d}
    (hz:z∈frontier (actualCapsule d D ε)):‖z-onAxis d (capsuleClamp D ε (capsuleAxial d z))‖=ε := by
  let F (w:Ambient d):ℝ:=‖capsuleCross d w‖^2+capsuleAxialExcess D ε (capsuleAxial d w)^2
  have hF:Continuous F:=by
    unfold F capsuleAxialExcess
    have hU:Continuous (capsuleAxial d):=(PiLp.continuousLinearEquiv 2 ℝ (fun _ :Fin (d+2)=>ℝ)).continuous |> (continuous_apply 0).comp
    have hV:Continuous (fun w:Ambient d=>‖capsuleCross d w‖^2):=by
      simp_rw [EuclideanSpace.norm_sq_eq,capsule_cross_apply]
      exact continuous_finset_sum _ (fun i hi=>((continuous_apply i.succ).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ :Fin (d+2)=>ℝ)).continuous).norm.pow 2)
    fun_prop
  have hC:closure (actualCapsule d D ε)⊆{w|F w≤ε^2}:=closure_minimal (fun w hw=>(capsule_mem_squared d hε hD.le w).1 hw |>.le) (isClosed_le hF continuous_const)
  have h1:F z≤ε^2:=hC (frontier_subset_closure hz)
  have h2:ε^2≤F z:=by
    apply le_of_not_gt
    intro H
    exact hz.2 (by rw [(capsule_open d D ε).interior_eq];exact (capsule_mem_squared d hε hD.le z).2 H)
  have hEq:F z=ε^2:=le_antisymm h1 h2
  have hs:|capsuleAxial d z-capsuleClamp D ε (capsuleAxial d z)|=capsuleAxialExcess D ε (capsuleAxial d z):=(capsule_clamp_spec D ε _ hD.le).2
  apply (sq_eq_sq₀ (norm_nonneg _) hε.le).1
  rw [capsule_axis_distance_sq]
  change ‖capsuleCross d z‖^2+capsuleAxialExcess D ε (capsuleAxial d z)^2=ε^2 at hEq
  rw [←hs,sq_abs] at hEq
  exact hEq
theorem capsule_ball_in (d:ℕ) {D ε t:ℝ} (ht:t∈Icc (-(D/2-ε)) (D/2-ε)):
    ball (onAxis d t) ε⊆actualCapsule d D ε:=by
  intro z hz
  refine ⟨onAxis d t,⟨t,ht,rfl⟩,z-onAxis d t,?_,?_⟩
  · simpa [mem_ball,dist_eq_norm] using hz
  · abel
#print axioms capsule_clamp_spec
#print axioms capsule_normal_frontier
#print axioms capsule_ball_in
end RobinFull
