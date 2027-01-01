import RobinLocalizedGraphs
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem localized_region_mem (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) {x y : ℝ} :
    planeCart x y∈(localizedRegion K β hβ).carrier↔
      localizedAxial K β hβ x∈Ioo (0:ℝ) 1 ∧
      y∈Ioo (localizedFloor K β hβ x) (localizedRoof K β hβ x) := by
  unfold localizedRegion
  rw [anisotropic_aligned_mem]
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  simp only [localizedFloor,localizedRoof,localizedAxial]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx,(div_lt_iff₀ he).mpr (by linarith [hy.1]),(lt_div_iff₀ he).mpr (by linarith [hy.2])⟩
  · rintro ⟨hx,hy⟩
    exact ⟨hx,by linarith [(div_lt_iff₀ he).mp hy.1],by linarith [(lt_div_iff₀ he).mp hy.2]⟩
def localizedMidpoint (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) :=
  planeCart 0 ((localizedRoof K β hβ 0+localizedFloor K β hβ 0)/2)
theorem localized_core_ball (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β)
    (hLarge : 8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β) :
    ball (localizedMidpoint K β hβ) (1/128:ℝ)⊆(localizedRegion K β hβ).carrier := by
  have hI (s:ℝ) (hs:s∈Icc (-1/4:ℝ) (1/4)) :=
    (localized_core_spec K hβ (s:=s) (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩)).1
  have H:=localized_graph_trim_lip K hβ (a:= -1/4) (b:=1/4) (δ:=1/8) (by norm_num) (by norm_num) hI
  have h0 : (0:ℝ)∈Icc (-1/4+1/8) (1/4-1/8):=by norm_num
  have hC:=localized_core_spec K hβ (s:=0) (by norm_num)
  have hW:=localized_width_deficit K hβ hC.1
  have hP := hW.2.trans hC.2
  have hW0 : 1/2≤localizedWidth K β hβ 0 := by
    have H':=mul_le_mul_of_nonneg_right hLarge hW.1
    linarith
  rw [localized_width_eq_graphs K hβ] at hW0
  intro z hz
  let x:=euclideanX z
  let y:=euclideanY z
  let m:=(localizedRoof K β hβ 0+localizedFloor K β hβ 0)/2
  have hX:=euclideanX_lipschitz.dist_le_mul z (localizedMidpoint K β hβ)
  have hY:=euclideanY_lipschitz.dist_le_mul z (localizedMidpoint K β hβ)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,localizedMidpoint,planeCart_x,planeCart_y,sub_zero] at hX hY
  have hx : |x|<1/128:=hX.trans_lt hz
  have hy : |y-m|<1/128:=hY.trans_lt hz
  have hxt : x∈Icc (-1/4+1/8) (1/4-1/8):=by
    have hh:=abs_lt.mp hx; exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hR:=H.1.dist_le_mul x hxt 0 h0
  have hF:=H.2.dist_le_mul x hxt 0 h0
  norm_num [Real.dist_eq] at hR hF
  have hr:=abs_le.mp hR
  have hf:=abs_le.mp hF
  have hY':=abs_lt.mp hy
  rw [←planeCart_reconstruct z]
  refine (localized_region_mem K hβ).mpr ⟨hI x (by constructor <;> linarith [hxt.1,hxt.2]),?_⟩
  constructor <;> dsimp [m] at hY' <;> linarith [hr.1,hr.2,hf.1,hf.2,hY'.1,hY'.2,hW0,hx]
#print axioms localized_region_mem
#print axioms localized_core_ball
end RobinFull
