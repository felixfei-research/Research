import BrownianSpanLagExtrema
open Set Filter Topology Metric
namespace BrownianSpan

theorem continuous_lag_extrema {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) :
    Continuous (upperInc W) ∧ Continuous (lowerInc W) := by
  have huc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hW
  have hmod : ∀ ω > 0, ∃ δ > 0, modulusAt W δ ω := by
    intro ω hw
    obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.1 huc ω hw
    refine ⟨r/2,by positivity,?_⟩
    intro s hs t ht hst
    exact le_of_lt (h s hs t ht (by
      rw [Real.dist_eq]
      linarith))
  constructor
  · rw [continuous_iff_continuousAt]
    intro h
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hmod (ε/4) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro k hk
    have hk' : |(h:ℝ)-k| ≤ δ := by
      simpa [Subtype.dist_eq,Real.dist_eq,abs_sub_comm] using hk.le
    rw [Real.dist_eq]
    linarith [(lag_extrema_modulus hW hh k h hk').1]
  · rw [continuous_iff_continuousAt]
    intro h
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hmod (ε/4) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro k hk
    have hk' : |(h:ℝ)-k| ≤ δ := by
      simpa [Subtype.dist_eq,Real.dist_eq,abs_sub_comm] using hk.le
    rw [Real.dist_eq]
    linarith [(lag_extrema_modulus hW hh k h hk').2]

theorem span_iff_extrema {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) (h : Lag) :
    h ∈ spanSet W ↔ lowerInc W h≤0 ∧ 0≤upperInc W h := by
  have hC := lagSamples_compact hW h
  have hN := lagSamples_nonempty W h
  constructor
  · intro hh
    exact ⟨csInf_le hC.bddBelow hh,le_csSup hC.bddAbove hh⟩
  · rintro ⟨hl,hu⟩
    have h₀ : ContinuousOn W (startRange h) := hW.mono (by
      intro x hx
      exact ⟨hx.1,(hx.2 : x≤1-(h:ℝ)).trans (by linarith [h.property.1])⟩)
    have h₁ : ContinuousOn (fun x => W (x+(h:ℝ))) (startRange h) := by
      apply hW.comp (continuous_id.add continuous_const).continuousOn
      intro x hx
      change x+(h:ℝ) ∈ timeUnit
      exact ⟨by linarith [hx.1,h.property.1],by linarith [hx.2]⟩
    have hP : IsPreconnected (lagSamples W h) :=
      isPreconnected_Icc.image _ (h₁.sub h₀)
    exact hP.ordConnected.out (hC.sInf_mem hN) (hC.sSup_mem hN) ⟨hl,hu⟩

theorem span_closed {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) : IsClosed (spanSet W) := by
  have h : spanSet W = {h | lowerInc W h≤0} ∩ {h | 0≤upperInc W h} := by
    ext h; exact span_iff_extrema hW h
  rw [h]
  have ⟨hu,hl⟩ := continuous_lag_extrema hW
  exact (isClosed_le hl continuous_const).inter (isClosed_le continuous_const hu)

theorem boundary_extremum_zero {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit) {h : Lag}
    (hh : h ∈ frontier (spanSet W)) : upperInc W h=0 ∨ lowerInc W h=0 := by
  have hS : h ∈ spanSet W := by
    rw [frontier, (span_closed hW).closure_eq] at hh
    exact hh.1
  obtain ⟨hl,hu⟩ := (span_iff_extrema hW h).1 hS
  by_contra! hn
  have hp : 0<upperInc W h := lt_of_le_of_ne hu hn.1.symm
  have hm : lowerInc W h<0 := lt_of_le_of_ne hl hn.2
  have ⟨hU,hL⟩ := continuous_lag_extrema hW
  have hOpen : IsOpen ({h | lowerInc W h<0} ∩ {h | 0<upperInc W h}) :=
    (isOpen_lt hL continuous_const).inter (isOpen_lt continuous_const hU)
  have hs : {h | lowerInc W h<0} ∩ {h | 0<upperInc W h} ⊆ spanSet W := by
    rintro k ⟨hl',hu'⟩
    exact (span_iff_extrema hW k).2 ⟨hl'.le,hu'.le⟩
  exact hh.2 (interior_maximal hs hOpen ⟨hm,hp⟩)

end BrownianSpan
