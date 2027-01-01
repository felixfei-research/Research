import RobinAlignedRoofRegion
import RobinSurfaceAllSupport
import SteklovAffineGradient
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
theorem planar_covector_cart (N : Point 2→L[ℝ]ℝ) (x y : ℝ) :
    N (planeCart x y)=x*N (planeCart 1 0)+y*N (planeCart 0 1) := by
  have H : planeCart x y=x•planeCart 1 0+y•planeCart 0 1 := by
    ext i
    fin_cases i <;> simp [planeCart,euclideanCoordinates,PiLp.smul_apply]
  rw [H,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
theorem planar_covector_cart_sub (N : Point 2→L[ℝ]ℝ) (x y s t : ℝ) :
    N (planeCart x y-planeCart s t)=(x-s)*N (planeCart 1 0)+(y-t)*N (planeCart 0 1) := by
  rw [map_sub,planar_covector_cart N x y,planar_covector_cart N s t]
  ring
theorem aligned_support_nonvertical (K : DiameterAlignedBody) {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1) (hS : ∀ z∈K.carrier,N (z-planeCart x y)≤0) :
    N (planeCart 0 1)≠0 := by
  intro H
  have h0:=hS _ K.left_point
  have h1:=hS _ K.right_point
  rw [planar_covector_cart_sub,H,mul_zero,add_zero] at h0 h1
  have hxN : N (planeCart 1 0)=0 := by
    apply le_antisymm
    · exact nonpos_of_mul_nonpos_right h1 (by linarith [hx.2])
    · have H' : (0-x:ℝ)≤0:=by linarith [hx.1]
      by_contra h
      have h' := mul_pos_of_neg_of_neg (by linarith [hx.1] : 0-x<0) (lt_of_not_ge h)
      linarith
  have he : N=0 := by
    ext z
    rw [←planeCart_reconstruct z,planar_covector_cart,H,hxN,mul_zero,mul_zero,add_zero]
    rfl
  rw [he,norm_zero] at hN
  norm_num at hN
theorem aligned_roof_normal_pos (K : DiameterAlignedBody) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1) (hS : ∀ z∈K.carrier,N (z-planeCart x (K.roof x))≤0) :
    0<N (planeCart 0 1) := by
  have H:=hS (planeCart x (K.floor x)) (K.floor_mem ⟨hx.1.le,hx.2.le⟩)
  rw [planar_covector_cart_sub,sub_self,zero_mul,zero_add] at H
  have hW:=aligned_width_positive K hx
  have hne:=aligned_support_nonvertical K hx N hN hS
  by_contra h
  have H':=mul_pos_of_neg_of_neg (sub_neg.mpr hW) (lt_of_le_of_ne (le_of_not_gt h) hne)
  linarith
theorem aligned_floor_normal_neg (K : DiameterAlignedBody) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (N : Point 2→L[ℝ]ℝ) (hN : ‖N‖=1) (hS : ∀ z∈K.carrier,N (z-planeCart x (K.floor x))≤0) :
    N (planeCart 0 1)<0 := by
  have H:=hS (planeCart x (K.roof x)) (K.roof_mem ⟨hx.1.le,hx.2.le⟩)
  rw [planar_covector_cart_sub,sub_self,zero_mul,zero_add] at H
  have hW:=aligned_width_positive K hx
  exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right H (sub_pos.mpr hW)) (aligned_support_nonvertical K hx N hN hS)
#print axioms planar_covector_cart
#print axioms planar_covector_cart_sub
#print axioms aligned_support_nonvertical
#print axioms aligned_roof_normal_pos
#print axioms aligned_floor_normal_neg
end RobinFull
