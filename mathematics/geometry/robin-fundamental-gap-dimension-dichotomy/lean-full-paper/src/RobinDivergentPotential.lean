import RobinAlignedThickness
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
def alignedThreshold (K : DiameterAlignedBody) (β : ℝ) := sliceUnitMu β (alignedThickness K)
def alignedPotential (K : DiameterAlignedBody) (β x : ℝ) := sliceUnitMu β (K.width x)-alignedThreshold K β
theorem aligned_threshold_pos (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) : 0<alignedThreshold K β :=
  slice_unit_mu_pos hβ (aligned_thickness_spec K).2.1
theorem aligned_potential_nonneg (K : DiameterAlignedBody) {β x : ℝ} (hβ : 0<β) (hx : x∈Ioo (0:ℝ) 1) :
    0≤alignedPotential K β x := by
  exact sub_nonneg.mpr ((slice_mu_strictAnti hβ).antitoneOn (show K.width x∈Ioi 0 from sub_pos.mpr (aligned_width_positive K hx))
    (aligned_thickness_spec K).2.1 ((aligned_thickness_spec K).2.2 x (Ioo_subset_Icc_self hx)))
theorem aligned_potential_min (K : DiameterAlignedBody) (β : ℝ) :
    alignedPotential K β (alignedMaxWidthPoint K)=0 := sub_self _
theorem aligned_potential_convex (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (alignedPotential K β) := by
  have hW : ConcaveOn ℝ (Ioo (0:ℝ) 1) K.width := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b ha hb hab
    exact K.width_concave.2 (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) ha hb hab
  have hC : ConvexOn ℝ (Ioo (0:ℝ) 1) (sliceUnitMu β∘K.width) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have ht:=hW.1 hx hy ha hb hab
    have hA : 0<K.width x:=sub_pos.mpr (aligned_width_positive K hx)
    have hB : 0<K.width y:=sub_pos.mpr (aligned_width_positive K hy)
    have hM : 0<a*K.width x+b*K.width y:=by
      by_cases h:a=0
      · have hb':b=1:=by linarith
        rw [h,zero_mul,zero_add,hb',one_mul];exact hB
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hA) (mul_nonneg hb hB.le)
    have hGe:=hW.2 hx hy ha hb hab
    have H1:=(slice_mu_strictAnti hβ).antitoneOn hM (show K.width (a • x+b • y)∈Ioi 0 from sub_pos.mpr (aligned_width_positive K ht)) hGe
    have H2:=(slice_mu_convex hβ).2 hA hB ha hb hab
    exact H1.trans H2
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have H:=hC.2 hx hy ha hb hab
  simp only [Function.comp_apply,smul_eq_mul] at H
  unfold alignedPotential
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun t=>t*alignedThreshold K β) hab]
theorem aligned_potential_width_deficit (K : DiameterAlignedBody) {β x : ℝ} (hβ : 0<β) (hx : x∈Ioo (0:ℝ) 1) :
    alignedThreshold K β*(1-K.width x/alignedThickness K)≤alignedPotential K β x := by
  have hE:=(aligned_thickness_spec K).2.1
  have hW : 0<K.width x:=sub_pos.mpr (aligned_width_positive K hx)
  have hM:=(aligned_thickness_spec K).2.2 x (Ioo_subset_Icc_self hx)
  have H:=(slice_mu_width_comparison hβ hW hM).1
  have hR : 1-K.width x/alignedThickness K≤alignedThickness K/K.width x-1 := by
    field_simp [hE.ne',hW.ne']
    nlinarith [sq_nonneg (alignedThickness K-K.width x)]
  have H':=mul_le_mul_of_nonneg_left hR (aligned_threshold_pos K hβ).le
  unfold alignedPotential
  change alignedThickness K/K.width x*alignedThreshold K β≤sliceUnitMu β (K.width x) at H
  nlinarith
#print axioms aligned_threshold_pos
#print axioms aligned_potential_nonneg
#print axioms aligned_potential_min
#print axioms aligned_potential_convex
#print axioms aligned_potential_width_deficit
end RobinFull
