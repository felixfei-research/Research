import RobinLocalizationScales
import RobinPotentialTail
import RobinAnisotropicH1
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def localizedCoreEnd (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) :=
  (potential_radius_core (aligned_thickness_spec K).1 (aligned_localization_radius_pos K hβ)
    (aligned_potential_convex K hβ) (aligned_potential_min K β)).choose
def localizedCenter (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) :=
  (alignedMaxWidthPoint K+localizedCoreEnd K β hβ)/2
def localizedAxial (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (s : ℝ) :=
  localizedCenter K β hβ+alignedLocalizationRadius K β*s
def localizedWidth (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (s : ℝ) :=
  K.width (localizedAxial K β hβ s)/alignedThickness K
def localizedPotential (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (s : ℝ) :=
  (alignedLocalizationRadius K β)^2*alignedPotential K β (localizedAxial K β hβ s)
def localizedRegion (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) : Region 2 :=
  anisotropicRegion (alignedRobinRegion K) (localizedCenter K β hβ)
    (alignedLocalizationRadius K β) (alignedThickness K)
    (aligned_localization_radius_pos K hβ) (aligned_thickness_spec K).2.1
theorem localized_core_spec (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {s : ℝ} (hs : |s|≤1/4) :
    localizedAxial K β hβ s∈Ioo (0:ℝ) 1 ∧ localizedPotential K β hβ s≤4 := by
  let m:=alignedMaxWidthPoint K
  let x:=localizedCoreEnd K β hβ
  let r:=alignedLocalizationRadius K β
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have H:=(potential_radius_core (aligned_thickness_spec K).1 (aligned_localization_radius_pos K hβ)
    (aligned_potential_convex K hβ) (aligned_potential_min K β)).choose_spec
  change x∈Ioo (0:ℝ) 1 ∧ r/2< |x-m| ∧ |x-m| ≤r ∧ ∀ t∈uIcc m x,r^2*alignedPotential K β t≤4 at H
  have ht : (m+x)/2+r*s∈uIcc m x := by
    rw [uIcc]
    have hS:=abs_le.mp hs
    rcases le_total m x with h|h
    · rw [min_eq_left h,max_eq_right h]
      have hD:=H.2.1
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hD
      constructor <;> nlinarith [mul_nonneg hr.le (show 0≤s+1/4 by linarith [hS.1]),mul_nonneg hr.le (show 0≤1/4-s by linarith [hS.2]),hD]
    · rw [min_eq_right h,max_eq_left h]
      have hD:=H.2.1
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hD
      constructor <;> nlinarith [mul_nonneg hr.le (show 0≤s+1/4 by linarith [hS.1]),mul_nonneg hr.le (show 0≤1/4-s by linarith [hS.2]),hD]
  have hM: m∈Ioo (0:ℝ) 1:=(aligned_thickness_spec K).1
  have ht' : (m+x)/2+r*s∈Ioo (0:ℝ) 1 := by
    rw [uIcc] at ht
    exact ⟨(lt_min hM.1 H.1.1).trans_le ht.1,ht.2.trans_lt (max_lt hM.2 H.1.2)⟩
  exact ⟨ht',H.2.2.2 _ ht⟩
theorem localized_width_deficit (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {s : ℝ}
    (hs : localizedAxial K β hβ s∈Ioo (0:ℝ) 1) :
    0≤1-localizedWidth K β hβ s ∧
    (alignedLocalizationRadius K β)^2*alignedThreshold K β*(1-localizedWidth K β hβ s)≤localizedPotential K β hβ s := by
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  refine ⟨sub_nonneg.mpr ((div_le_one he).mpr ((aligned_thickness_spec K).2.2 _ (Ioo_subset_Icc_self hs))),?_⟩
  have H:=mul_le_mul_of_nonneg_left (aligned_potential_width_deficit K hβ hs)
    (sq_nonneg (alignedLocalizationRadius K β))
  unfold localizedWidth localizedPotential
  exact (by convert H using 1;ring)
theorem localized_region_box (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {z : Point 2}
    (hz : z∈(localizedRegion K β hβ).carrier) :
    localizedAxial K β hβ (euclideanX z)∈Ioo (0:ℝ) 1 ∧ |euclideanY z| ≤1 := by
  have H : anisotropicPull (localizedCenter K β hβ) (alignedLocalizationRadius K β) (alignedThickness K) z ∈
      (alignedRobinRegion K).carrier:=hz
  have H' := aligned_vertical_abs_le_thickness K (interior_subset H)
  change |alignedThickness K*euclideanY z| ≤alignedThickness K at H'
  rw [abs_mul,abs_of_pos (aligned_thickness_spec K).2.1] at H'
  exact ⟨by
    have hX:=aligned_planar_mem.mp (show planeCart (localizedAxial K β hβ (euclideanX z))
      (alignedThickness K*euclideanY z)∈(alignedRobinRegion K).carrier from H)
    exact hX.1,le_of_mul_le_mul_left (by simpa using H') (aligned_thickness_spec K).2.1⟩
#print axioms localized_core_spec
#print axioms localized_width_deficit
#print axioms localized_region_box
end RobinFull
