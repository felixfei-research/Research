import SylvesterRigidity
import SylvesterCapNormalize
import SylvesterBeta

open Set MeasureTheory intervalIntegral
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

namespace NormalBody

theorem triangle_slices (K : NormalBody) {x : ℝ}
    (h : K.carrier = convexHull ℝ ({(0,0),(1,0),(x,K.height)} : Set Plane))
    {z : ℝ} (hz : z ∈ Icc 0 K.height) :
    K.left z = x/K.height*z ∧ K.right z = 1+(x/K.height-1/K.height)*z := by
  let a := x/K.height
  have ha : a*K.height=x := div_mul_cancel₀ _ K.height_pos.ne'
  have hK : K.carrier = middle a K.height := by rw [middle_eq_hull a K.height K.height_pos,ha]; exact h
  have hs : K.slice z = Icc (a*z) (1+(a-1/K.height)*z) := by
    ext p
    change (p,z) ∈ K.carrier ↔ _
    rw [hK]
    change ((z ∈ Icc 0 K.height ∧ 0 ≤ p-a*z) ∧ p-(a-1/K.height)*z ≤ 1) ↔
      a*z ≤ p ∧ p ≤ 1+(a-1/K.height)*z
    constructor
    · rintro ⟨⟨_,h₁⟩,h₂⟩; exact ⟨by linarith,by linarith⟩
    · rintro ⟨hl,hr⟩; exact ⟨⟨hz,by linarith⟩,by linarith⟩
  have h' := (K.endpoints hz).2.2
  rw [hs] at h'
  have hn : a*z ≤ 1+(a-1/K.height)*z := by
    have hh := (div_le_one K.height_pos).mpr hz.2
    have E : (1/K.height)*z = z/K.height := by ring
    linarith [show 1+(a-1/K.height)*z - (a*z) = 1-z/K.height by rw [←E]; ring]
  have hL := (K.endpoints hz).1
  have hR := (K.endpoints hz).2.1
  rw [hs] at hL hR
  exact ⟨le_antisymm (h' ▸ (show a*z ∈ Icc (a*z) (1+(a-1/K.height)*z) from ⟨le_rfl,hn⟩)).1 hL.1,
    le_antisymm hR.2 (h' ▸ (show 1+(a-1/K.height)*z ∈ Icc (a*z) (1+(a-1/K.height)*z) from ⟨hn,le_rfl⟩)).2⟩

theorem triangle_width (K : NormalBody) (h : K.isTriangle) :
    K.height=2 ∧ ∀ z ∈ Icc 0 K.height, K.width z = 1-z/2 := by
  obtain ⟨x,hx⟩ := h
  have he (z : ℝ) (hz : z ∈ Icc 0 K.height) : K.width z = 1-z/K.height := by
    obtain ⟨h₁,h₂⟩ := K.triangle_slices hx hz
    rw [width,h₁,h₂]
    ring
  have hh : capArea K.extendedWidth K.height 0 = K.height/2 := by
    unfold capArea
    have hi : (∫ z in 0..K.height,K.extendedWidth z) = ∫ z in 0..K.height, (1/K.height)*(K.height-z) := by
      apply integral_congr
      intro z hz
      rw [uIcc_of_le K.height_pos.le] at hz
      rw [K.extendedWidth_eq hz,he z hz]
      field_simp [K.height_pos.ne']
    rw [hi]
    have ht : (fun z : ℝ => (1/K.height)*(K.height-z)) = fun z => 1-(1/K.height)*(z-0) := by
      ext z; field_simp [K.height_pos.ne']; ring
    rw [ht,affine_cap,sub_zero]
    field_simp [K.height_pos.ne']
    ring
  have h2 : K.height=2 := by rw [K.total_width_integral] at hh; linarith
  exact ⟨h2,fun z hz => by rw [he z hz,h2]⟩

theorem triangle_match_baseline (K : NormalBody) (h : K.isTriangle) {z : ℝ}
    (hz : z ∈ Icc 0 K.height) :
    K.baseline z = z*K.width z/2 := by
  obtain ⟨hH,hw⟩ := K.triangle_width h
  have ha : capArea K.extendedWidth K.height z = (1-z/2)^2 := by
    unfold capArea
    have ht : (∫ u in z..K.height, K.extendedWidth u) =
      ∫ u in z..K.height, (1-(z/2))-(1/2)*(u-z) := by
      apply integral_congr
      intro u hu
      rw [uIcc_of_le hz.2] at hu
      have h' : u ∈ Icc 0 K.height := ⟨hz.1.trans hu.1,hu.2⟩
      rw [K.extendedWidth_eq h',hw u h']
      ring
    rw [ht,affine_cap,hH]
    ring
  have hnon : 0 ≤ 1-z/2 := by have h := hz.2; rw [hH] at h; linarith
  unfold baseline
  rw [ha, Real.sqrt_sq hnon,hw z hz]
  ring

theorem triangle_of_three (K : NormalBody) (P : Plane)
    (h : K.carrier = convexHull ℝ ({(0,0),(1,0),P} : Set Plane)) :
    K.isTriangle := by
  have hp : P ∈ K.carrier := h.symm ▸ subset_convexHull ℝ _ (by simp)
  have hpH : P.2 ≤ K.height := (K.heightBounds hp).2
  have hs : K.carrier ⊆ {p : Plane | p.2 ≤ P.2} := by
    rw [h]
    refine convexHull_min ?_ ?_
    · intro p hp'
      rcases (show p=(0,0) ∨ p=(1,0) ∨ p=P by
        simpa only [mem_insert_iff,mem_singleton_iff] using hp') with rfl|rfl|rfl
      · exact (K.heightBounds hp).1
      · exact (K.heightBounds hp).1
      · exact (le_rfl : p.2 ≤ p.2)
    · rintro p hp q hq a b ha hb hab
      change a*p.2+b*q.2 ≤ P.2
      have hp' := mul_le_mul_of_nonneg_left (show p.2 ≤ P.2 from hp) ha
      have hq' := mul_le_mul_of_nonneg_left (show q.2 ≤ P.2 from hq) hb
      nlinarith [congrArg (fun t : ℝ => t*P.2) hab]
  obtain ⟨x,hx⟩ := K.top_attained
  have hHP : K.height ≤ P.2 := hs hx
  exact ⟨P.1, by rwa [show (P.1,K.height)=P from Prod.ext rfl (le_antisymm hHP hpH)]⟩

end NormalBody
end SylvesterTriangle
