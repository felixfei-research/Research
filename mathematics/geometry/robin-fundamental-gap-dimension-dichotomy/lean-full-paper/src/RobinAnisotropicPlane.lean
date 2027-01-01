import RobinAlignedThickness
import RobinPlaneChart
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
def anisotropicPull (c L e : ℝ) (p : Point 2) : Point 2 :=
  planeCart (c+L*euclideanX p) (e*euclideanY p)
def anisotropicPush (c L e : ℝ) (p : Point 2) : Point 2 :=
  planeCart ((euclideanX p-c)/L) (euclideanY p/e)
theorem anisotropic_pull_cont (c L e : ℝ) : Continuous (anisotropicPull c L e) := by
  unfold anisotropicPull
  exact robinPlaneCLE.symm.continuous.comp ((continuous_const.add (continuous_const.mul euclideanX_lipschitz.continuous)).prodMk
    (continuous_const.mul euclideanY_lipschitz.continuous))
theorem anisotropic_push_cont (c L e : ℝ) : Continuous (anisotropicPush c L e) := by
  unfold anisotropicPush
  exact robinPlaneCLE.symm.continuous.comp (((euclideanX_lipschitz.continuous.sub continuous_const).div_const _).prodMk
    (euclideanY_lipschitz.continuous.div_const _))
theorem anisotropic_push_pull (c L e : ℝ) (hL : L≠0) (he : e≠0) (z : Point 2) :
    anisotropicPush c L e (anisotropicPull c L e z)=z := by
  unfold anisotropicPush anisotropicPull
  simp only [planeCart_x,planeCart_y,add_sub_cancel_left,div_eq_mul_inv]
  rw [mul_comm L, mul_assoc, mul_inv_cancel₀ hL,mul_one,mul_comm e,mul_assoc,mul_inv_cancel₀ he,mul_one,planeCart_reconstruct]
theorem anisotropic_pull_push (c L e : ℝ) (hL : L≠0) (he : e≠0) (z : Point 2) :
    anisotropicPull c L e (anisotropicPush c L e z)=z := by
  unfold anisotropicPush anisotropicPull
  simp only [planeCart_x,planeCart_y,mul_div_cancel₀ _ hL,mul_div_cancel₀ _ he,add_sub_cancel]
  rw [planeCart_reconstruct]
def anisotropicHomeo (c L e : ℝ) (hL : 0<L) (he : 0<e) : Point 2≃ₜ Point 2 where
  toEquiv := ⟨anisotropicPull c L e,anisotropicPush c L e,anisotropic_push_pull c L e hL.ne' he.ne',
    anisotropic_pull_push c L e hL.ne' he.ne'⟩
  continuous_toFun := anisotropic_pull_cont c L e
  continuous_invFun := anisotropic_push_cont c L e
theorem anisotropic_combo (c L e : ℝ) (p q : Point 2) {a b : ℝ} (h : a+b=1) :
    anisotropicPull c L e (a•p+b•q)=a•anisotropicPull c L e p+b•anisotropicPull c L e q := by
  unfold anisotropicPull
  rw [←planeCart_affine]
  congr 1
  · change c+L*(a*euclideanX p+b*euclideanX q)=a*(c+L*euclideanX p)+b*(c+L*euclideanX q)
    nlinarith [congrArg (fun t=>t*c) h]
  · change e*(a*euclideanY p+b*euclideanY q)=a*(e*euclideanY p)+b*(e*euclideanY q)
    ring
def anisotropicRegion (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) : Region 2 where
  carrier := anisotropicPull c L e ⁻¹' K.carrier
  open_carrier := K.open_carrier.preimage (anisotropic_pull_cont c L e)
  bounded := ((anisotropicHomeo c L e hL he).isCompact_preimage.2 K.compactClosure).isBounded.subset (preimage_mono subset_closure)
  convex := by
    intro x hx y hy a b ha hb hab
    change anisotropicPull c L e (a•x+b•y)∈K.carrier
    rw [anisotropic_combo c L e x y hab]
    exact K.convex hx hy ha hb hab
  nonempty := by
    obtain ⟨z,hz⟩:=K.nonempty
    exact ⟨anisotropicPush c L e z,by change anisotropicPull c L e (anisotropicPush c L e z)∈K.carrier; rwa [anisotropic_pull_push c L e hL.ne' he.ne']⟩
theorem anisotropic_aligned_mem (K : DiameterAlignedBody) (c L e : ℝ) (hL : 0<L) (he : 0<e) {x y : ℝ} :
    planeCart x y∈(anisotropicRegion (alignedRobinRegion K) c L e hL he).carrier ↔
      c+L*x∈Ioo (0:ℝ) 1 ∧ e*y∈Ioo (K.floor (c+L*x)) (K.roof (c+L*x)) := by
  change anisotropicPull c L e (planeCart x y)∈(alignedRobinRegion K).carrier ↔ _
  unfold anisotropicPull
  simp only [planeCart_x,planeCart_y]
  exact aligned_planar_mem
#print axioms anisotropic_pull_cont
#print axioms anisotropic_push_cont
#print axioms anisotropic_push_pull
#print axioms anisotropic_pull_push
#print axioms anisotropic_combo
#print axioms anisotropicRegion
#print axioms anisotropic_aligned_mem
end RobinFull
