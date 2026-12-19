import SpanGaussianNoTie
import Mathlib.Analysis.Convex.Topology
open Set
namespace BrownianSpanGlobal

def strip (B : Set (ℝ × ℝ)) (a b : ℝ) :=
  B ∩ lag ⁻¹' Ioo a b

lemma lag_combo (x y : ℝ × ℝ) (u v : ℝ) :
    lag (u • x+v • y) = u*lag x+v*lag y := by
  change u*x.2+v*y.2-(u*x.1+v*y.1)=_
  unfold lag
  ring

lemma convex_strip {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) (a b : ℝ) :
    Convex ℝ (strip B a b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨hB hx.1 hy.1 hu hv huv,?_⟩
  change lag (u • x+v • y) ∈ Ioo a b
  rw [lag_combo]
  exact convex_Ioo a b hx.2 hy.2 hu hv huv

lemma strip_from_edge {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) {a b : ℝ}
    {x y : ℝ × ℝ} (hx : x∈B) (hy : y∈strip B a b)
    (hl : lag x∈Icc a b) :
    x ∈ closure (strip B a b) := by
  have hs : openSegment ℝ x y ⊆ strip B a b := by
    rw [openSegment_eq_image]
    rintro z ⟨k,hk,rfl⟩
    have hk₀ : 0<k := hk.1
    have hk₁ : k<1 := hk.2
    have hk' : 0≤1-k := by linarith
    refine ⟨hB hx hy.1 hk' hk₀.le (by ring),?_⟩
    change lag ((1-k) • x+k • y) ∈ Ioo a b
    rw [lag_combo]
    have hyl : a<lag y := hy.2.1
    have hyu : lag y<b := hy.2.2
    have L := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hl.1 hk')
      (mul_lt_mul_of_pos_left hyl hk₀)
    have U := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hl.2 hk')
      (mul_lt_mul_of_pos_left hyu hk₀)
    exact ⟨by linarith,by linarith⟩
  exact closure_mono hs (segment_subset_closure_openSegment (left_mem_segment ℝ x y))

/-- At a nonextreme lag, relative interior in the physical time square
allows a deformation in both lag directions. -/
structure TimeBoxAt (a b t : ℝ) : Prop where
  unit : t∈Icc (0:ℝ) 1
  box : t∈Icc a b
  down : 0<t → a<t
  up : t<1 → t<b

theorem box_strict_strips {a b c d s t l cut : ℝ}
    (hs : TimeBoxAt a b s) (ht : TimeBoxAt c d t) (hl : t-s=l)
    (hl0 : 0<l) (hl1 : l<1) (hcut : l≠cut) :
    let B := Icc a b ×ˢ Icc c d
    let R := strip B (min l cut) (max l cut)
    R.Nonempty ∧ (s,t)∈closure R := by
  let B := Icc a b ×ˢ Icc c d
  have hB : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hzB : (s,t)∈B := ⟨hs.box,ht.box⟩
  have hzLag : lag (s,t)∈Icc (min l cut) (max l cut) := by
    change t-s ∈ Icc (min l cut) (max l cut)
    rw [hl]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  have hw : (strip B (min l cut) (max l cut)).Nonempty := by
    rcases lt_or_gt_of_ne hcut with hlt|hgt
    · rw [min_eq_left hlt.le,max_eq_right hlt.le]
      by_cases ht' : t<1
      · let ε := min (d-t) (cut-l)/2
        have he : 0<ε := div_pos (lt_min (sub_pos.mpr (ht.up ht')) (sub_pos.mpr hlt)) (by norm_num)
        have hE1 : ε≤(d-t)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hE2 : ε≤(cut-l)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        refine ⟨(s,t+ε),⟨hs.box,⟨by linarith [ht.box.1],by linarith [ht.box.2]⟩⟩,?_⟩
        change t+ε-s∈Ioo l cut
        exact ⟨by linarith,by linarith⟩
      · have hs' : 0<s := by linarith [ht.unit.2,hl1,not_lt.mp ht']
        let ε := min (s-a) (cut-l)/2
        have he : 0<ε := div_pos (lt_min (sub_pos.mpr (hs.down hs')) (sub_pos.mpr hlt)) (by norm_num)
        have hE1 : ε≤(s-a)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hE2 : ε≤(cut-l)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        refine ⟨(s-ε,t),⟨⟨by linarith [hs.box.1],by linarith [hs.box.2]⟩,ht.box⟩,?_⟩
        change t-(s-ε)∈Ioo l cut
        exact ⟨by linarith,by linarith⟩
    · rw [min_eq_right hgt.le,max_eq_left hgt.le]
      have hs' : s<1 := by linarith [ht.unit.2,hl0]
      let ε := min (b-s) (l-cut)/2
      have he : 0<ε := div_pos (lt_min (sub_pos.mpr (hs.up hs')) (sub_pos.mpr hgt)) (by norm_num)
      have hE1 : ε≤(b-s)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hE2 : ε≤(l-cut)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      refine ⟨(s+ε,t),⟨⟨by linarith [hs.box.1],by linarith [hs.box.2]⟩,ht.box⟩,?_⟩
      change t-(s+ε)∈Ioo cut l
      exact ⟨by linarith,by linarith⟩
  obtain ⟨y,hy⟩ := hw
  exact ⟨⟨y,hy⟩,strip_from_edge hB hzB hy hzLag⟩

end BrownianSpanGlobal
