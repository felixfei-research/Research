import SylvesterBody
import Mathlib.Topology.Semicontinuous

open Set Filter
open scoped Topology
noncomputable section
namespace SylvesterTriangle
namespace NormalBody
variable (K : NormalBody)

theorem slice_left_lsc : LowerSemicontinuousOn K.left (Icc 0 K.height) := by
  intro y hy c hc
  let C : Set ℝ := Prod.snd '' (K.carrier ∩ {p | p.1 ≤ c})
  have hC : IsClosed C := ((K.compact.inter_right
    (isClosed_le continuous_fst continuous_const)).image continuous_snd).isClosed
  have hyC : y ∈ Cᶜ := by
    rintro ⟨⟨u,v⟩, ⟨hu,huc⟩, rfl⟩
    change u ∈ K.slice v at hu
    rw [(K.endpoints hy).2.2] at hu
    exact (not_le.mpr hc) (hu.1.trans huc)
  filter_upwards [(hC.isOpen_compl.eventually_mem hyC).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htI
  by_contra! hn
  exact ht ⟨(K.left t,t),⟨(K.endpoints htI).1,hn⟩,rfl⟩

theorem slice_neg_right_lsc : LowerSemicontinuousOn (fun y => -K.right y) (Icc 0 K.height) := by
  intro y hy c hc
  let C : Set ℝ := Prod.snd '' (K.carrier ∩ {p | -c ≤ p.1})
  have hC : IsClosed C := ((K.compact.inter_right
    (isClosed_le continuous_const continuous_fst)).image continuous_snd).isClosed
  have hyC : y ∈ Cᶜ := by
    rintro ⟨⟨u,v⟩,⟨hu,hcu⟩,rfl⟩
    change u ∈ K.slice v at hu
    rw [(K.endpoints hy).2.2] at hu
    change -c ≤ u at hcu
    linarith [hu.2]
  filter_upwards [(hC.isOpen_compl.eventually_mem hyC).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htI
  by_contra! hn
  exact ht ⟨(K.right t,t),⟨(K.endpoints htI).2.1,by dsimp; linarith⟩,rfl⟩

theorem convex_interval_usc {H : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc 0 H) f) :
    UpperSemicontinuousOn f (Icc 0 H) := by
  intro y hy c hc
  let M := max (|(f 0-f y)/y|) (|(f H-f y)/(H-y)|)
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hg : Continuous fun t : ℝ => f y + |t-y| * M := by fun_prop
  have hh : (fun t : ℝ => f y+|t-y| * M) y < c := by simpa using hc
  filter_upwards [((isOpen_lt hg continuous_const).eventually_mem hh).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htc ht
  apply lt_of_le_of_lt _ htc
  rcases lt_trichotomy t y with hlt|heq|hgt
  · have hy0 : 0 < y := ht.1.trans_lt hlt
    let b := (y-t)/y
    have hb : b ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hlt.le) hy0.le,(div_le_one hy0).2 (by linarith [ht.1])⟩
    have hm := hf.2 hy ⟨le_rfl,hy.1.trans hy.2⟩ (sub_nonneg.mpr hb.2) hb.1 (show 1-b+b=1 by ring)
    change f ((1-b)*y+b*0) ≤ (1-b)*f y+b*f 0 at hm
    have hyMix : (1-b)*y+b*0=t := by dsimp [b]; field_simp <;> ring
    rw [hyMix] at hm
    calc
      _ ≤ (1-b)*f y+b*f 0 := hm
      _ = f y+(y-t)*((f 0-f y)/y) := by dsimp [b]; ring
      _ ≤ _ := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        have hA := (le_abs_self ((f 0-f y)/y)).trans (le_max_left _ ((|(f H-f y)/(H-y)|)))
        linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hlt.le)]
  · subst t; simp
  · have hyH : y < H := hgt.trans_le ht.2
    let b := (t-y)/(H-y)
    have hb : b ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hgt.le) (sub_pos.mpr hyH).le,
       (div_le_one (sub_pos.mpr hyH)).2 (by linarith [ht.2])⟩
    have hm := hf.2 hy ⟨hy.1.trans hy.2,le_rfl⟩ (sub_nonneg.mpr hb.2) hb.1 (show 1-b+b=1 by ring)
    change f ((1-b)*y+b*H) ≤ (1-b)*f y+b*f H at hm
    have hyMix : (1-b)*y+b*H=t := by
      dsimp [b]; field_simp [sub_ne_zero.mpr hyH.ne'] <;> ring
    rw [hyMix] at hm
    calc
      _ ≤ (1-b)*f y+b*f H := hm
      _ = f y+(t-y)*((f H-f y)/(H-y)) := by dsimp [b]; ring
      _ ≤ _ := by
        rw [abs_of_pos (sub_pos.mpr hgt)]
        have hA := (le_abs_self ((f H-f y)/(H-y))).trans (le_max_right (|(f 0-f y)/y|) _)
        exact add_le_add_left (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hgt.le)) _

theorem left_continuous : ContinuousOn K.left (Icc 0 K.height) := by
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  refine ⟨K.slice_left_lsc,convex_interval_usc ⟨convex_Icc _ _,?_⟩⟩
  intro x hx y hy a b ha hb hab
  exact (K.chord_endpoints hx hy ha hb hab).1

theorem right_continuous : ContinuousOn K.right (Icc 0 K.height) := by
  suffices h : ContinuousOn (fun y => -K.right y) (Icc 0 K.height) by simpa using h.neg
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  refine ⟨K.slice_neg_right_lsc,convex_interval_usc ⟨convex_Icc _ _,?_⟩⟩
  intro x hx y hy a b ha hb hab
  have h := (K.chord_endpoints hx hy ha hb hab).2
  simp only [smul_eq_mul]
  linarith

theorem width_continuous : ContinuousOn K.width (Icc 0 K.height) :=
  K.right_continuous.sub K.left_continuous

def extendedWidth (t : ℝ) : ℝ := K.width (max 0 (min K.height t))

theorem extendedWidth_eq {t : ℝ} (ht : t ∈ Icc 0 K.height) :
    K.extendedWidth t = K.width t := by
  simp [extendedWidth,min_eq_right ht.2,max_eq_right ht.1]

theorem extendedWidth_continuous : Continuous K.extendedWidth := by
  unfold extendedWidth
  apply K.width_continuous.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
  intro t
  exact ⟨le_max_left _ _,max_le K.height_pos.le (min_le_left _ _)⟩

end NormalBody
end SylvesterTriangle
