import RobinLocalizedGraphs
import RobinAlignedSlopeBounds
import RobinBoundedLipschitzProducts
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
def corePhysicalLeft (K : DiameterAlignedBody) (β:ℝ) (hβ:0<β):=localizedAxial K β hβ (-1/8)
def corePhysicalRight (K : DiameterAlignedBody) (β:ℝ) (hβ:0<β):=localizedAxial K β hβ (1/8)
def physicalCoreWidth (K : DiameterAlignedBody) (x:ℝ):=K.width x/alignedThickness K
def physicalCoreMidline (K : DiameterAlignedBody) (x:ℝ):=(K.roof x+K.floor x)/2
def physicalCoreFrequency (K : DiameterAlignedBody) (β x:ℝ):=
  movingFrequency (β*alignedThickness K) (physicalCoreWidth K x)/alignedThickness K
theorem core_physical_interval_trim (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) :
    Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)⊆
      Ioo (alignedLocalizationRadius K β/8) (1-alignedLocalizationRadius K β/8) := by
  have h1 := (localized_core_spec K hβ (s:= -1/4) (by norm_num)).1
  have h2 := (localized_core_spec K hβ (s:=1/4) (by norm_num)).1
  intro x hx
  unfold corePhysicalLeft corePhysicalRight localizedAxial at hx
  unfold localizedAxial at h1 h2
  constructor <;> linarith [hx.1,hx.2,h1.1,h2.2]
theorem core_physical_rescale (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {x:ℝ}
    (hx:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) :
    let s:=(x-localizedCenter K β hβ)/alignedLocalizationRadius K β
    |s| ≤1/8 ∧ localizedAxial K β hβ s=x := by
  let r:=alignedLocalizationRadius K β
  let c:=localizedCenter K β hβ
  have hr:0<r:=aligned_localization_radius_pos K hβ
  change c+r*(-1/8)≤x ∧ x≤c+r*(1/8) at hx
  dsimp
  refine ⟨abs_le.mpr ⟨(le_div_iff₀ hr).mpr (by linarith [hx.1]),(div_le_iff₀ hr).mpr (by linarith [hx.2])⟩,?_⟩
  change c+r*((x-c)/r)=x
  field_simp [hr.ne'];ring
theorem core_physical_width_bound (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge : 8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β) {x:ℝ}
    (hx:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) :
    1/2≤physicalCoreWidth K x ∧ physicalCoreWidth K x≤1 ∧
      (alignedLocalizationRadius K β)^2*alignedPotential K β x≤4 := by
  let s:=(x-localizedCenter K β hβ)/alignedLocalizationRadius K β
  have H:=core_physical_rescale K hβ hx
  change |s| ≤1/8 ∧ localizedAxial K β hβ s=x at H
  have hc:=localized_core_spec K hβ (H.1.trans (by norm_num : (1/8:ℝ)≤1/4))
  have hD:=localized_width_deficit K hβ hc.1
  have hW : 1/2≤localizedWidth K β hβ s:=by
    have hM:=mul_le_mul_of_nonneg_right hLarge hD.1
    linarith [hD.2.trans hc.2]
  unfold localizedWidth at hW hD
  unfold localizedPotential at hc
  rw [H.2] at hW hD hc
  exact ⟨hW,by change K.width x/alignedThickness K≤1; linarith [hD.1],hc.2⟩
theorem core_physical_graph_lips (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) :
    LipschitzOnWith (8*alignedThickness K/alignedLocalizationRadius K β).toNNReal K.roof
      (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) ∧
    LipschitzOnWith (8*alignedThickness K/alignedLocalizationRadius K β).toNNReal K.floor
      (Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) := by
  have hr:=aligned_localization_radius_pos K hβ
  have H:=aligned_roof_floor_trim_lip K (show 0<alignedLocalizationRadius K β/8 by positivity)
  have he:alignedThickness K/(alignedLocalizationRadius K β/8)=8*alignedThickness K/alignedLocalizationRadius K β:=by ring
  rw [he] at H
  have hs: Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)⊆Icc (alignedLocalizationRadius K β/8) (1-alignedLocalizationRadius K β/8):=
    (core_physical_interval_trim K hβ).trans Ioo_subset_Icc_self
  exact ⟨H.1.mono hs,H.2.mono hs⟩
#print axioms core_physical_interval_trim
#print axioms core_physical_rescale
#print axioms core_physical_width_bound
#print axioms core_physical_graph_lips
end RobinFull
