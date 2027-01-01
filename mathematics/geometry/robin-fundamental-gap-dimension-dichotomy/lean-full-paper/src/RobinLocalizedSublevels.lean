import RobinLocalizedInnerBall
import RobinPotentialTail
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
def localizedProjection (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) :=
  localizedAxial K β hβ ⁻¹' Ioo (0:ℝ) 1
def localizedSublevel (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (A : ℝ) :=
  {s∈localizedProjection K β hβ|localizedPotential K β hβ s≤A}
theorem localized_potential_convex (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) :
    ConvexOn ℝ (localizedProjection K β hβ) (localizedPotential K β hβ) := by
  have hEq (x y a b : ℝ) (hab:a+b=1) :
      localizedAxial K β hβ (a*x+b*y)=a*localizedAxial K β hβ x+b*localizedAxial K β hβ y:=by
    unfold localizedAxial; nlinarith [congrArg (fun t=>t*localizedCenter K β hβ) hab]
  have hV:=aligned_potential_convex K hβ
  refine ⟨?_,?_⟩
  · intro x hx y hy a b ha hb hab
    change localizedAxial K β hβ (a*x+b*y)∈Ioo (0:ℝ) 1
    rw [hEq x y a b hab]
    exact hV.1 hx hy ha hb hab
  · intro x hx y hy a b ha hb hab
    have H:=hV.2 hx hy ha hb hab
    simp only [smul_eq_mul] at H ⊢
    unfold localizedPotential
    rw [hEq x y a b hab]
    have H':=mul_le_mul_of_nonneg_left H (sq_nonneg (alignedLocalizationRadius K β))
    linarith only [H']
theorem localized_sublevel_convex (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) (A:ℝ) :
    Convex ℝ (localizedSublevel K β hβ A) := by
  have hV:=localized_potential_convex K hβ
  intro x hx y hy a b ha hb hab
  refine ⟨hV.1 hx.1 hy.1 ha hb hab,?_⟩
  have H:=hV.2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at H
  exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb,congrArg (fun t=>t*A) hab])
theorem localized_core_sublevel (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {A : ℝ} (hA : 4≤A) :
    Icc (-1/4:ℝ) (1/4)⊆localizedSublevel K β hβ A := by
  intro s hs
  have H:=localized_core_spec K hβ (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩)
  exact ⟨H.1,H.2.trans hA⟩
theorem localized_center_dist_max (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) :
    |localizedCenter K β hβ-alignedMaxWidthPoint K| ≤alignedLocalizationRadius K β/2 := by
  have H:=(potential_radius_core (aligned_thickness_spec K).1 (aligned_localization_radius_pos K hβ)
    (aligned_potential_convex K hβ) (aligned_potential_min K β)).choose_spec.2.2.1
  unfold localizedCenter
  rw [show (alignedMaxWidthPoint K+localizedCoreEnd K β hβ)/2-alignedMaxWidthPoint K =
      (localizedCoreEnd K β hβ-alignedMaxWidthPoint K)/2 by ring,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
  exact div_le_div_of_nonneg_right H (by norm_num)
theorem localized_potential_tail (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {s : ℝ}
    (hs : s∈localizedProjection K β hβ) (hS : 3≤ |s|) :
    |s| /16≤localizedPotential K β hβ s := by
  let r:=alignedLocalizationRadius K β
  let c:=localizedCenter K β hβ
  let m:=alignedMaxWidthPoint K
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hC: |c-m| ≤r/2:=localized_center_dist_max K hβ
  have H : r * |s| ≤ |localizedAxial K β hβ s-m|+r/2 := by
    have H':=abs_add_le (localizedAxial K β hβ s-m) (m-c)
    rw [show localizedAxial K β hβ s-m+(m-c)=r*s by unfold localizedAxial;ring,abs_mul,abs_of_pos hr,abs_sub_comm m c] at H'
    linarith
  have hD : 2*r≤ |localizedAxial K β hβ s-m| := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hS)]
  have hTail:=potential_radius_tail (aligned_thickness_spec K).1 hr (aligned_potential_convex K hβ)
    (aligned_potential_min K β) hs hD
  change |localizedAxial K β hβ s-m| /(8*r)≤localizedPotential K β hβ s at hTail
  have hT: |s| /16≤ |localizedAxial K β hβ s-m| /(8*r) := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<16) (by positivity : 0<8*r)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hS)]
  exact hT.trans hTail
theorem localized_sublevel_bounded (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {A : ℝ} (hA : 4≤A) :
    localizedSublevel K β hβ A⊆Icc (-16*A) (16*A) := by
  intro s hs
  have H : |s| ≤16*A := by
    by_cases hS:3≤ |s|
    · linarith [(localized_potential_tail K hβ hs.1 hS).trans hs.2]
    · linarith
  exact ⟨by linarith [(abs_le.mp H).1],(abs_le.mp H).2⟩
#print axioms localized_potential_convex
#print axioms localized_sublevel_convex
#print axioms localized_core_sublevel
#print axioms localized_center_dist_max
#print axioms localized_potential_tail
#print axioms localized_sublevel_bounded
end RobinFull
