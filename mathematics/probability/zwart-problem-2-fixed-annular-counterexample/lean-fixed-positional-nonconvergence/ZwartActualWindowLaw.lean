import ZwartBandExtraction
open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

variable {PE LE W : Type*} [MeasurableSpace PE] [MeasurableSpace LE]
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [HasOuterApproxClosed W]

theorem actual_excursion_window_distinction
    (β : ℝ) (P : Measure PE) (L : Measure LE)
    (pv : PE→ℝ→ℝ) (pζ : PE→ℝ) (lζ : LE→ℝ) (pWin : ℕ→PE×ℝ→W) (lWin : ℕ→LE×ℝ→W)
    (read : W→ℝ→ℝ) (lo hi : W→ℝ) (hlo : Continuous lo) (hhi : Continuous hi)
    (hpζ : Measurable pζ) (hlζ : Measurable lζ)
    (hpW : ∀ j, Measurable (pWin j)) (hlW : ∀ j, Measurable (lWin j))
    (hMean0 : meanDuration P pζ≠0) (hMeanTop : meanDuration P pζ≠⊤)
    (hLTop : meanDuration L lζ≠⊤)
    (hRead : ∀ j e s v, v∈Icc 0 1 → read (pWin j (e,s)) v=pv e (s+smallBand j*v))
    (hExtrema : ∀ w a b, (∀ v∈Icc 0 1, a≤read w v ∧ read w v≤b) → a≤lo w ∧ hi w≤b)
    (hMeas : ∀ j, MeasurableSet (bandEvent β read lo hi j))
    (psRough : 0<P (roughExcursion β pv pζ))
    (lcfsHolder : ∀ j, ∀ᵐ e ∂L, ∀ s, (e,s)∈allowedStarts lζ (smallBand j) →
      HolderAround β (read (lWin j (e,s))) (Icc 0 1)) :
    ∃ (j : ℕ) (F : W →ᵇ ℝ), (∀ x, lo x<smallBand j/2 ∨ largeBand j+1<hi x → F x=0) ∧
      (∫ w, F w ∂rootLaw P pζ (smallBand j) (pWin j)) ≠
      (∫ w, F w ∂rootLaw L lζ (smallBand j) (lWin j)) := by
  let E := bandEvent β read lo hi
  let A := fun j => {e : PE | ∃ a b, a<b ∧ Ioo a b ⊆ Prod.mk e ⁻¹'
    (pWin j ⁻¹' E j ∩ allowedStarts pζ (smallBand j))}
  have hCover : roughExcursion β pv pζ ⊆ ⋃ j, A j := by
    intro e he
    obtain ⟨j,a,b,hab,hJ⟩ := each_rough_excursion_gives_band β pv pζ pWin read lo hi hRead hExtrema he
    exact mem_iUnion_of_mem j ⟨a,b,hab,hJ⟩
  have hSome : ∃ j, 0<P (A j) := by
    by_contra! hn
    have hz : P (⋃ j, A j)=0 := measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (hn j)
    exact (not_lt_of_ge ((measure_mono hCover).trans_eq hz)) psRough
  obtain ⟨j,hj⟩ := hSome
  let μ := rootLaw P pζ (smallBand j) (pWin j)
  let ν := rootLaw L lζ (smallBand j) (lWin j)
  have hs : 0<smallBand j := by unfold smallBand; positivity
  letI : IsFiniteMeasure μ := win_measure_finite P pζ hpζ _ hs.le _ (hpW j) hMeanTop
  letI : IsFiniteMeasure ν := win_measure_finite L lζ hlζ _ hs.le _ (hlW j) hLTop
  have hP : 0<μ (E j) := actual_root_positive hpζ (hpW j) hMean0 hMeanTop (hMeas j) (A j) hj (fun _ he => he)
  have hL : ν (E j)=0 := actual_root_zero hlζ (hlW j) (hMeas j) (by
    filter_upwards [lcfsHolder j] with e he s hs
    exact fun h => h.2.2 (he s hs))
  obtain ⟨F,hS,hD⟩ := actual_positive_band_separator μ ν lo hi hlo hhi hs (E j) (hMeas j) hP hL
    (fun _ h => ⟨h.1,h.2.1⟩)
  exact ⟨j,F,hS,hD⟩
end
end ZwartFixed
