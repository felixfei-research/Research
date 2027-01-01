import RobinAnisotropicInner
import RobinAlignedSlopeBounds
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
def boundedThinRegion (K : DiameterAlignedBody) : Region 2 :=
  anisotropicRegion (alignedRobinRegion K) 0 1 (alignedThickness K) zero_lt_one (aligned_thickness_spec K).2.1
def boundedThinCenter (K : DiameterAlignedBody) : Point 2 :=
  planeCart (1/2) ((K.roof (1/2)+K.floor (1/2))/(2*alignedThickness K))
theorem bounded_thin_region_mem (K : DiameterAlignedBody) {x y : ℝ} :
    planeCart x y∈(boundedThinRegion K).carrier ↔ x∈Ioo (0:ℝ) 1 ∧
      alignedThickness K*y∈Ioo (K.floor x) (K.roof x) := by
  unfold boundedThinRegion
  simpa only [zero_add,one_mul] using (anisotropic_aligned_mem K 0 1 (alignedThickness K) zero_lt_one (aligned_thickness_spec K).2.1 (x:=x) (y:=y))
theorem bounded_thin_region_box (K : DiameterAlignedBody) {z : Point 2} (hz : z∈(boundedThinRegion K).carrier) :
    euclideanX z∈Ioo (0:ℝ) 1 ∧ |euclideanY z|≤1 := by
  have H : planeCart (euclideanX z) (euclideanY z)∈(boundedThinRegion K).carrier:=by simpa only [planeCart_reconstruct] using hz
  obtain ⟨hx,hy⟩:=bounded_thin_region_mem K |>.mp H
  refine ⟨hx,?_⟩
  have hMem : planeCart (euclideanX z) (alignedThickness K*euclideanY z)∈K.carrier:=
    interior_subset (aligned_planar_mem.2 ⟨hx,hy⟩)
  have hA:=aligned_vertical_abs_le_thickness K hMem
  change |alignedThickness K*euclideanY z|≤_ at hA
  have he:=(aligned_thickness_spec K).2.1
  rw [abs_mul,abs_of_pos he] at hA
  exact le_of_mul_le_mul_left (by simpa using hA) he
theorem bounded_thin_center_height (K : DiameterAlignedBody) : |euclideanY (boundedThinCenter K)|≤1 := by
  have hR:=aligned_vertical_abs_le_thickness K (K.roof_mem (by norm_num : (1/2:ℝ)∈Icc 0 1))
  have hF:=aligned_vertical_abs_le_thickness K (K.floor_mem (by norm_num : (1/2:ℝ)∈Icc 0 1))
  change |K.roof (1/2)|≤_ at hR
  change |K.floor (1/2)|≤_ at hF
  have he:=(aligned_thickness_spec K).2.1
  change |(K.roof (1/2)+K.floor (1/2))/(2*alignedThickness K)|≤1
  rw [abs_div,abs_of_pos (by positivity : 0<2*alignedThickness K)]
  exact (div_le_iff₀ (by positivity : 0<2*alignedThickness K)).mpr (by linarith [abs_add_le (K.roof (1/2)) (K.floor (1/2))])
theorem bounded_thin_uniform_ball (K : DiameterAlignedBody) :
    ball (boundedThinCenter K) (1/128:ℝ)⊆(boundedThinRegion K).carrier := by
  intro z hz
  let x:=euclideanX z
  let y:=euclideanY z
  let e:=alignedThickness K
  let m:=(K.roof (1/2)+K.floor (1/2))/(2*e)
  have he : 0<e:=(aligned_thickness_spec K).2.1
  have Hx:=euclideanX_lipschitz.dist_le_mul z (boundedThinCenter K)
  have Hy:=euclideanY_lipschitz.dist_le_mul z (boundedThinCenter K)
  change dist z (boundedThinCenter K)<1/128 at hz
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at Hx Hy
  change |x-1/2|≤dist z (boundedThinCenter K) at Hx
  change |y-m|≤dist z (boundedThinCenter K) at Hy
  have hx:=Hx.trans_lt hz
  have hy:=Hy.trans_lt hz
  have hx' : x∈Ioo (0:ℝ) 1:=by obtain ⟨h1,h2⟩:=abs_lt.mp hx; constructor <;> linarith
  have hxt : x∈Icc (1/8:ℝ) (1-1/8):=by obtain ⟨h1,h2⟩:=abs_lt.mp hx;constructor <;> linarith
  have hL:=aligned_roof_floor_trim_lip K (by norm_num : (0:ℝ)<1/8)
  have hR:=hL.1.dist_le_mul x hxt (1/2) (by norm_num)
  have hF:=hL.2.dist_le_mul x hxt (1/2) (by norm_num)
  change 0<alignedThickness K at he
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (div_nonneg he.le (by norm_num))] at hR hF
  have hR' : |K.roof x-K.roof (1/2)|<e/16:=by
    apply hR.trans_lt
    change alignedThickness K/(1/8)*|x-1/2|<e/16
    have H:=mul_lt_mul_of_pos_left hx (show 0<e by exact he)
    dsimp [e] at H ⊢
    linarith
  have hF' : |K.floor x-K.floor (1/2)|<e/16:=by
    apply hF.trans_lt
    change alignedThickness K/(1/8)*|x-1/2|<e/16
    have H:=mul_lt_mul_of_pos_left hx (show 0<e by exact he)
    dsimp [e] at H ⊢
    linarith
  have hW : e/2≤K.roof (1/2)-K.floor (1/2) := by
    have H:=aligned_width_min_bound K (show (1/2:ℝ)∈Ioo 0 1 by norm_num)
    norm_num [DiameterAlignedBody.width] at H
    dsimp [e]
    linarith
  have hM : e*m=(K.roof (1/2)+K.floor (1/2))/2 := by
    dsimp [m,e]
    field_simp [he.ne']
  have hY : -(e/128)<e*y-e*m ∧ e*y-e*m<e/128 := by
    obtain ⟨h1,h2⟩:=abs_lt.mp hy
    constructor
    · nlinarith [mul_lt_mul_of_pos_left h1 he]
    · nlinarith [mul_lt_mul_of_pos_left h2 he]
  rw [hM] at hY
  rw [←planeCart_reconstruct z]
  apply bounded_thin_region_mem K |>.mpr
  refine ⟨hx',?_⟩
  obtain ⟨hr1,hr2⟩:=abs_lt.mp hR'
  obtain ⟨hf1,hf2⟩:=abs_lt.mp hF'
  exact ⟨by linarith [hW,hY.1],by linarith [hW,hY.2]⟩
#print axioms bounded_thin_region_mem
#print axioms bounded_thin_region_box
#print axioms bounded_thin_center_height
#print axioms bounded_thin_uniform_ball
end RobinFull
