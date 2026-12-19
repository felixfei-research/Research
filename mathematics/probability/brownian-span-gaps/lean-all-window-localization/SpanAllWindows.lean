import SpanReverseInterior
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace BrownianSpanGlobal
open BrownianSpan

def UniqueRationalCutPairs (W : ℝ → ℝ) : Prop :=
  ∀ q : ℚ, (q:ℝ)∈Ioo 0 1 → (q:ℝ)∉spans W → ∀ l : ℝ,
    (IsGreatest (spans W ∩ Iic (q:ℝ)) l ∨ IsLeast (spans W ∩ Ici (q:ℝ)) l) →
    ∀ z₁ z₂, z₁ ∈ pairs W → z₂ ∈ pairs W → lag z₁=l → lag z₂=l → z₁=z₂

lemma spans_unit {W : ℝ → ℝ} : spans W ⊆ timeUnit := by
  rintro _ ⟨⟨s,t⟩,⟨⟨⟨hs,ht⟩,hst⟩,_⟩,rfl⟩
  exact ⟨by dsimp [lag]; exact sub_nonneg.mpr hst,
      by dsimp [lag]; linarith [ht.2,hs.1]⟩

theorem all_windows_actual_local_lower {W : ℝ → ℝ} (hW : Continuous W)
    (hForward : ForwardFamily W) (hReverse : ReverseFamily W)
    (hOsc : ReverseEndpointOsc W) (hUnique : UniqueRationalCutPairs W)
    (hInit : ∃ r > 0, Icc (0:ℝ) r ⊆ spans W) (hEnd : 1 ∉ spans W) :
    ∀ a b : ℝ, (realLagBoundary W ∩ Ioo a b).Nonempty → statedLocalLower W a b := by
  rintro a b ⟨x,hx,hJ⟩
  obtain ⟨r,hr,hbase⟩ := hInit
  have hx' : x∈frontier (spans W) := real_boundary_in_ambient hW hx
  have hS : IsCompact (spans W) := (compact_pairs hW).image lag_cont
  have hxS : x∈spans W := hS.isClosed.closure_eq ▸ hx'.1
  have hx1 : x<1 := lt_of_le_of_ne (spans_unit hxS).2 (fun h=>hEnd (h ▸ hxS))
  have hx0 : 0<x := by
    apply lt_of_le_of_ne (spans_unit hxS).1
    intro h
    obtain ⟨z,hz,hzx⟩ := hx
    have hzlt : (z:ℝ)<r := by rw [hzx,←h]; exact hr
    apply hz.2
    apply interior_maximal (t := (Subtype.val : Lag → ℝ) ⁻¹' Iio r)
    · intro y hy
      exact span_subtype_iff.mpr (hbase ⟨y.2.1,hy.le⟩)
    · exact isOpen_Iio.preimage continuous_subtype_val
    · exact hzlt
  obtain ⟨q,l,hq,hGap,hlJ,hlCut⟩ := rationalCut_extremizer_in_window hS hx' hx0 hx1 hJ
  have hlS : l∈spans W := hlCut.elim (fun h=>h.1.1) (fun h=>h.1.1)
  have hll : 0<l := by
    rcases hlCut with h|h
    · let e := min r ((q:ℝ)/2)
      have he : 0<e := lt_min hr (div_pos hq.1 (by norm_num))
      have heS : e ∈ spans W := hbase ⟨he.le,min_le_left _ _⟩
      have heq : e ≤ (q:ℝ) := (min_le_right r ((q:ℝ)/2)).trans (half_le_self hq.1.le)
      have hel : e≤l := h.2 ⟨heS,heq⟩
      exact he.trans_le hel
    · exact hq.1.trans_le h.1.2
  have hl1 : l<1 := lt_of_le_of_ne (spans_unit hlS).2 (fun h=>hEnd (h ▸ hlS))
  obtain ⟨z,hz,hlz⟩ := hlS
  have hu : ∀ t ∈ pairs W, lag t=l → t=z :=
    fun t ht hl => hUnique q hq hGap l hlCut t z ht hz hl hlz
  rcases hlCut with h|h
  · exact outer_extremizer_yields_actual_copy hW hForward hlJ ⟨hll,hl1⟩ hGap h hz hlz hu
  · obtain ⟨hz0,hz1⟩ := least_cut_pair_is_interior hW hOsc hq.1 hGap h hz hlz
    exact inner_extremizer_yields_actual_copy hW hReverse hlJ ⟨hll,hl1⟩ hGap h hz hlz hz0 hz1 hu

end BrownianSpanGlobal
