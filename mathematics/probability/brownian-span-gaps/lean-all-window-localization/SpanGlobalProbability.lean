import SpanAERampLaw
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace BrownianSpanGlobal
open BrownianSpan

theorem cut_extreme_positive_lt_one {W : ℝ → ℝ} {q l : ℝ} {left : Bool}
    (hq : 0<q) (hInit : ∃ r>0, Icc (0:ℝ) r ⊆ spans W)
    (hEnd : 1∉spans W) (hX : Extremal W left q l) :
    l ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨r,hr,hbase⟩ := hInit
  cases left
  · have h : IsLeast (spans W ∩ Ici q) l := hX
    exact ⟨hq.trans_le h.1.2,lt_of_le_of_ne (spans_unit h.1.1).2 (fun he=>hEnd (he ▸ h.1.1))⟩
  · have h : IsGreatest (spans W ∩ Iic q) l := hX
    let e := min r (q/2)
    have he : 0<e := lt_min hr (div_pos hq (by norm_num))
    have heS : e∈spans W := hbase ⟨he.le,min_le_left _ _⟩
    have heq : e≤q := (min_le_right r (q/2)).trans (half_le_self hq.le)
    exact ⟨he.trans_le (h.2 ⟨heS,heq⟩),
      lt_of_le_of_ne (spans_unit h.1.1).2 (fun h1 => hEnd (h1 ▸ h.1.1))⟩

theorem ae_unique_actual_rational_cuts {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (W : Ω → ℝ → ℝ)
    (hRamp : ∀ I : TieBoxes, I.valid → Nonempty (RampLaw (Ξ:=Ξ) μ W I))
    (hInit : ∀ᵐ ω ∂μ, ∃ r>0, Icc (0:ℝ) r ⊆ spans (W ω))
    (hEnd : ∀ᵐ ω ∂μ, 1∉spans (W ω)) :
    ∀ᵐ ω ∂μ, UniqueRationalCutPairs (W ω) := by
  have hfixed (I : TieBoxes) (q : ℚ) (left : Bool) :
      ∀ᵐ ω ∂μ, I.valid → ∀ l∈Ioo (0:ℝ) 1, l≠(q:ℝ) → Extremal (W ω) left q l →
        ∀ x y, I.atPairs x y → x ∈ pairs (W ω) → y ∈ pairs (W ω) →
          lag x=l → lag y=l → False := by
    by_cases hI : I.valid
    · obtain ⟨D⟩ := hRamp I hI
      exact (fixed_rational_box_no_tie μ W hI D q left).mono (fun _ h _=>h)
    · exact ae_of_all _ (fun _ hi=> (hI hi).elim)
  have hAll : ∀ᵐ ω ∂μ, ∀ (I : TieBoxes) (q : ℚ) (left : Bool), I.valid →
      ∀ l∈Ioo (0:ℝ) 1, l≠(q:ℝ) → Extremal (W ω) left q l →
        ∀ x y, I.atPairs x y → x ∈ pairs (W ω) → y ∈ pairs (W ω) →
          lag x=l → lag y=l → False :=
    ae_all_iff.mpr (fun I=>ae_all_iff.mpr (fun q=>ae_all_iff.mpr (hfixed I q)))
  filter_upwards [hAll,hInit,hEnd] with ω hAll h0 h1
  intro q hq hGap l hCut x y hx hy hlx hly
  have hlS : l∈spans (W ω) := hCut.elim (fun h=>h.1.1) (fun h=>h.1.1)
  have hne : l ≠ (q:ℝ) := fun h => hGap (h ▸ hlS)
  have hOri : ∃ (left : Bool), Extremal (W ω) left q l := by
    rcases hCut with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨left,hX⟩ := hOri
  have hl : l∈Ioo (0:ℝ) 1 := cut_extreme_positive_lt_one hq.1 h0 h1 hX
  by_contra hxy
  have hEndNe : x.2≠y.2 := by
    intro he
    apply hxy
    apply Prod.ext _ he
    change x.2-x.1=l at hlx
    change y.2-y.1=l at hly
    linarith
  have hxL : 0<lag x := hlx ▸ hl.1
  have hyL : 0<lag y := hly ▸ hl.1
  rcases lt_or_gt_of_ne hEndNe with h|h
  · obtain ⟨I,hI,hB⟩ := choose_tie_boxes hy.1.1 hx.1.1 hyL hxL h
    exact hAll I q left hI l hl hne hX y x hB hy hx hly hlx
  · obtain ⟨I,hI,hB⟩ := choose_tie_boxes hx.1.1 hy.1.1 hxL hyL h
    exact hAll I q left hI l hl hne hX x y hB hx hy hlx hly

/-- The lower part of Part II (1) on a single event, for every real window.
Inputs are only fixed rational window copies and the named independent
Gaussian/endpoint laws. No random-window survival or no-tie hypothesis. -/
theorem ae_partII_section5_all_windows {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (W : Ω → ℝ → ℝ)
    (hW : ∀ᵐ ω ∂μ, Continuous (W ω))
    (hForward : ∀ (p q H : ℚ), 0≤(p:ℝ) → (q:ℝ)≤1 → (H:ℝ)<((q:ℝ)-(p:ℝ))/2 →
      ∀ᵐ ω ∂μ, SuppliesFixedCopies (forward (W ω) p q) (W ω q-W ω p) H)
    (hReverse : ∀ (p q H : ℚ), 0<(p:ℝ) → (p:ℝ)<(q:ℝ) → (q:ℝ)<1 →
      (H:ℝ)<(p:ℝ) → (H:ℝ)<1-(q:ℝ) →
      ∀ᵐ ω ∂μ, SuppliesFixedCopies (backward (W ω) p q) (W ω q-W ω p) H)
    (hOsc : ∀ᵐ ω ∂μ, ReverseEndpointOsc (W ω))
    (hRamp : ∀ I : TieBoxes, I.valid → Nonempty (RampLaw (Ξ:=Ξ) μ W I))
    (hInit : ∀ᵐ ω ∂μ, ∃ r>0, Icc (0:ℝ) r ⊆ spans (W ω))
    (hEnd : ∀ᵐ ω ∂μ, 1∉spans (W ω)) :
    ∀ᵐ ω ∂μ, ∀ a b : ℝ, (realLagBoundary (W ω) ∩ Ioo a b).Nonempty →
      statedLocalLower (W ω) a b := by
  have hF (p q H : ℚ) : ∀ᵐ ω ∂μ, 0≤(p:ℝ) → (q:ℝ)≤1 → (H:ℝ)<((q:ℝ)-(p:ℝ))/2 →
      SuppliesFixedCopies (forward (W ω) p q) (W ω q-W ω p) H := by
    by_cases h : 0≤(p:ℝ) ∧ (q:ℝ)≤1 ∧ (H:ℝ)<((q:ℝ)-(p:ℝ))/2
    · exact (hForward p q H h.1 h.2.1 h.2.2).mono (fun _ hw _ _ _=>hw)
    · exact ae_of_all _ (fun _ a b c=> (h ⟨a,b,c⟩).elim)
  have hB (p q H : ℚ) : ∀ᵐ ω ∂μ, 0<(p:ℝ) → (p:ℝ)<(q:ℝ) → (q:ℝ)<1 →
      (H:ℝ)<(p:ℝ) → (H:ℝ)<1-(q:ℝ) →
      SuppliesFixedCopies (backward (W ω) p q) (W ω q-W ω p) H := by
    by_cases h : 0<(p:ℝ) ∧ (p:ℝ)<(q:ℝ) ∧ (q:ℝ)<1 ∧
        (H:ℝ)<(p:ℝ) ∧ (H:ℝ)<1-(q:ℝ)
    · exact (hReverse p q H h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).mono (fun _ hw _ _ _ _ _=>hw)
    · exact ae_of_all _ (fun _ a b c d e=> (h ⟨a,b,c,d,e⟩).elim)
  have hFa : ∀ᵐ ω ∂μ, ForwardFamily (W ω) :=
    ae_all_iff.mpr (fun p=>ae_all_iff.mpr (fun q=>ae_all_iff.mpr (hF p q)))
  have hBa : ∀ᵐ ω ∂μ, ReverseFamily (W ω) :=
    ae_all_iff.mpr (fun p=>ae_all_iff.mpr (fun q=>ae_all_iff.mpr (hB p q)))
  have hUa := ae_unique_actual_rational_cuts μ W hRamp hInit hEnd
  filter_upwards [hW,hFa,hBa,hOsc,hUa,hInit,hEnd] with ω a b c d e f g
  exact all_windows_actual_local_lower a b c d e f g

end BrownianSpanGlobal
