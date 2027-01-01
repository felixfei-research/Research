import RobinCapsuleFieldBoundary
import RobinBoundedLipschitzProducts
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1500000
def capSignedNormal (D ε x:ℝ):ℝ:=max (-1) (min 1 ((x-capsuleClamp D ε x)/ε))
theorem cap_signed_normal_bound (D ε x:ℝ):|capSignedNormal D ε x|≤1:=by
  unfold capSignedNormal
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem cap_signed_normal_lip (D ε:ℝ):∃ C:ℝ≥0,LipschitzWith C (capSignedNormal D ε) := by
  have hC:LipschitzWith 1 (capsuleClamp D ε):=by
    change LipschitzWith 1 (fun x:ℝ=>max (-(D/2-ε)) (min x (D/2-ε)))
    simpa only [id_eq,min_comm] using ((LipschitzWith.id.const_min (D/2-ε)).const_max (-(D/2-ε)))
  have hD:LipschitzWith (1+1) (fun x:ℝ=>x-capsuleClamp D ε x):=LipschitzWith.id.sub hC
  let C:ℝ≥0:=(2*|ε⁻¹|).toNNReal
  have H:LipschitzWith C (fun x:ℝ=>(x-capsuleClamp D ε x)/ε):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H:=hD.dist_le_mul x y
    rw [Real.dist_eq] at H ⊢
    change |(x-capsuleClamp D ε x)/ε-(y-capsuleClamp D ε y)/ε|≤((2*|ε⁻¹|).toNNReal:ℝ)*dist x y
    rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (abs_nonneg _)),←sub_div,abs_div,div_eq_mul_inv,←abs_inv]
    have H':=mul_le_mul_of_nonneg_right H (abs_nonneg ε⁻¹)
    push_cast at H'
    nlinarith
  refine ⟨C,?_⟩
  change LipschitzWith C (fun x:ℝ=>max (-1) (min 1 ((x-capsuleClamp D ε x)/ε)))
  exact (H.const_min (1:ℝ)).const_max (-1)
theorem cap_signed_normal_eq (D ε x:ℝ) (hε:0<ε) (hD:ε≤D/2) (hx:|x|≤D/2):
    capSignedNormal D ε x=(x-capsuleClamp D ε x)/ε := by
  have hC:|x-capsuleClamp D ε x|≤ε:=by
    rw [(capsule_clamp_spec D ε x hD).2]
    exact max_le hε.le (by linarith)
  have H:=abs_le.mp hC
  unfold capSignedNormal
  rw [min_eq_right ((div_le_iff₀ hε).2 (by linarith)),max_eq_right ((le_div_iff₀ hε).2 (by linarith))]
theorem cap_signed_normal_frontier (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {z:Ambient d} (hz:z∈frontier (actualCapsule d D ε)):
    capSignedNormal D ε (capsuleAxial d z)=capsuleNormal d D ε z 0 := by
  rw [cap_normal_coordinate,if_pos rfl]
  apply cap_signed_normal_eq D ε _ hε hD.le
  have H:=capsule_normal_frontier d hε hD hz
  have H':‖z-onAxis d (capsuleClamp D ε (capsuleAxial d z))‖^2=ε^2:=congrArg (fun x:ℝ=>x^2) H
  rw [capsule_axis_distance_sq] at H'
  have hx:|capsuleAxial d z-capsuleClamp D ε (capsuleAxial d z)|≤ε:=by
    apply le_of_sq_le_sq _ hε.le
    rw [sq_abs]
    nlinarith [sq_nonneg ‖capsuleCross d z‖]
  rw [(capsule_clamp_spec D ε _ hD.le).2] at hx
  have H'':|capsuleAxial d z|-(D/2-ε)≤ε:=(le_max_right _ _).trans hx
  linarith
#print axioms cap_signed_normal_bound
#print axioms cap_signed_normal_lip
#print axioms cap_signed_normal_eq
#print axioms cap_signed_normal_frontier
end RobinFull
