import GinibreEdgeWeakActualState

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3300000

theorem edgeAiryStrip_all_in_box_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ)
    (D : EdgeUnmarkedAiryStripData ν K F₂) (a s : ℝ) (ha : 0 < a) :
    Tendsto (fun m : ℕ => (ν.prod (edgeExpMarks a ha)).real
      {z | ∃ i < D.count s z.1, (z.2 i,D.height s i z.1) ∉ edgeStripWindow s (m:ℝ) (s+m)})
      atTop (𝓝 0) := by
  let μ := edgeExpMarks a ha
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  let B (m : ℕ) := edgeStripWindow s (m:ℝ) (s+m)
  let A (m : ℕ) := {z : Ω × (ℕ → ℝ) | ∃ i < D.count s z.1,
    (z.2 i,D.height s i z.1) ∉ B m}
  have hA (m) : MeasurableSet (A m) := by
    have he : A m = ⋃ i : ℕ, {z : Ω × (ℕ → ℝ) | i < D.count s z.1} ∩
        ((fun z : Ω × (ℕ → ℝ) => (z.2 i,D.height s i z.1)) ⁻¹' B m)ᶜ := by
      ext z
      simp [A]
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_lt measurable_const ((D.count_measurable s).comp measurable_fst)).inter
        ((((measurable_pi_apply i).comp measurable_snd).prodMk
          ((D.height_measurable s i).comp measurable_fst))
            (measurableSet_Icc.prod measurableSet_Icc)).compl
  have H := tendsto_integral_of_dominated_convergence (μ := ν.prod μ) (fun _ => (1:ℝ))
    (F := fun m => (A m).indicator (fun _ => (1:ℝ))) (f := fun _ => (0:ℝ))
    (fun m => (measurable_const.indicator (hA m)).aestronglyMeasurable) (integrable_const _)
    (fun m => by filter_upwards [] with x; by_cases hx : x ∈ A m <;> simp [hx])
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.height_lower s),
        Measure.quasiMeasurePreserving_snd.ae (edgeExpMarks_nonneg a ha)] with z hz hu
      apply Tendsto.congr' _ tendsto_const_nhds
      have hbox (i : ℕ) (hi : i ∈ Finset.range (D.count s z.1)) :
          ∀ᶠ m : ℕ in atTop, (z.2 i,D.height s i z.1) ∈ B m := by
        obtain ⟨r,hr⟩ := exists_nat_ge (max (z.2 i) (D.height s i z.1-s))
        filter_upwards [eventually_ge_atTop r] with m hm
        have hmr : (r:ℝ) ≤ m := by exact_mod_cast hm
        exact ⟨⟨hu i,(le_max_left _ _).trans (hr.trans hmr)⟩,
          ⟨(hz i (Finset.mem_range.mp hi)).le,by linarith [(le_max_right _ _).trans (hr.trans hmr)]⟩⟩
      filter_upwards [(Finset.eventually_all _).2 hbox] with m hm
      exact (indicator_of_notMem (show z ∉ A m from fun ⟨i,hi,hn⟩ => hn (hm i (Finset.mem_range.mpr hi))) _).symm)
  simp only [integral_indicator (hA _),integral_const,smul_eq_mul,mul_one,Measure.real,
    Measure.restrict_apply_univ,mul_zero] at H
  exact H

theorem edgeActual_weakLaws_common_compact {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hc : EdgeCriticalDenseness P)
    (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a s : ℝ) (ha : Real.sqrt 2 ≤ a) (HT : ∀ v, EdgeHermiteStripInput v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (StripWeakState (ℝ × ℝ)), IsCompact K ∧
      (edgeAiryStripWeakLaw D a s ((Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha) :
        Measure (StripWeakState (ℝ × ℝ))).real Kᶜ < ε ∧
      ∀ᶠ n in atTop, (edgeActualStripWeakLaw n a s : Measure (StripWeakState (ℝ × ℝ))).real Kᶜ < ε := by
  have ha0 : 0 < a := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha
  let μ := edgeExpMarks a ha0
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha0
  obtain ⟨k,hRCount,hACount⟩ := edgeActual_and_reference_count_tight ν P Ai F₂ H hc D a s ha HT
    (ε/2) (by positivity)
  have hRT := edgeAiryStrip_all_in_box_tendsto ν (edgeAiryReference Ai) F₂ D a s ha0
  have hT : EdgeActualStripTight a s := by
    rcases eq_or_lt_of_le ha with hh | hh
    · subst a; exact edgeCritical_strip_actual_noescape s (HT (s-1))
    · exact edge_strip_actual_noescape a s hh (HT s)
  obtain ⟨U,hU,V,hV,hAT⟩ := hT (ε/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_ge (max U (V-s))
  obtain ⟨b,hRb,hmb⟩ := ((hRT.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))).and
    (eventually_ge_atTop m)).exists
  have hMR : (m:ℝ) ≤ (b:ℝ) := by exact_mod_cast hmb
  have hUb : U ≤ (b:ℝ) := (le_max_left _ _).trans (hm.trans hMR)
  have hVb : V ≤ s+(b:ℝ) := by linarith [(le_max_right U (V-s)).trans (hm.trans hMR)]
  let B := edgeStripWindow s (b:ℝ) (s+b)
  let C := stripWeakSector B k
  have hC : IsCompact C := isCompact_stripWeakSector (isCompact_Icc.prod isCompact_Icc) k
  have hBC : MeasurableSet Cᶜ := hC.isClosed.measurableSet.compl
  refine ⟨C,hC,?_,?_⟩
  · change ((ν.prod μ).map (edgeAiryStripState D s)).real Cᶜ < ε
    rw [Measure.real,Measure.map_apply (measurable_edgeAiryStripState D s) hBC]
    change (ν.prod μ).real ((edgeAiryStripState D s) ⁻¹' Cᶜ) < ε
    let A := {z : Ω × (ℕ → ℝ) | k+1 ≤ D.count s z.1}
    let E := {z : Ω × (ℕ → ℝ) | ∃ i < D.count s z.1, (z.2 i,D.height s i z.1) ∉ B}
    have hSub : edgeAiryStripState D s ⁻¹' Cᶜ ⊆ A ∪ E := by
      intro z hz
      by_contra hn
      have hNA : z ∉ A := fun h => hn (Or.inl h)
      have hNE : z ∉ E := fun h => hn (Or.inr h)
      have hk : D.count s z.1 ≤ k := by change ¬ k+1 ≤ D.count s z.1 at hNA; omega
      apply hz
      show edgeAiryStripState D s z ∈ stripCountSector B k
      exact Set.mem_iUnion.2 ⟨D.count s z.1,Set.mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk),
        ⟨_,fun i _ => by_contra (fun hi => hNE ⟨i.val,i.isLt,hi⟩),rfl⟩⟩⟩
    have hRA : (ν.prod μ).real A < ε/2 := by
      change (ν.prod μ).real (Prod.fst ⁻¹' {x | k+1 ≤ D.count s x}) < ε/2
      unfold Measure.real
      rw [← Measure.map_apply measurable_fst
        (measurableSet_le measurable_const (D.count_measurable s)),Measure.map_fst_prod,
        measure_univ,one_smul]
      exact hRCount
    have hRE : (ν.prod μ).real E < ε/2 := hRb
    exact ((measureReal_mono hSub).trans (measureReal_union_le A E)).trans_lt (by linarith)
  · filter_upwards [hACount,hAT] with n hnK hnE
    let A := {x : EdgeConfig n | k+1 ≤ edgeChartStripCount n s x}
    let E := {x : EdgeConfig n | ∃ i, edgeChartPoint n x i ∈ edgeStrip s \ edgeStripWindow s U V}
    have hE : (edgeChartProbability n a).real E ≤ ε/2 := by
      unfold E
      rw [edgeChart_hit_probability_exact n a (edgeStrip s \ edgeStripWindow s U V) ((measurableSet_Ici.prod measurableSet_Ici).diff
        (measurableSet_Icc.prod measurableSet_Icc))]
      exact hnE
    have hSub : edgeActualStripState n s ⁻¹' Cᶜ ⊆ A ∪ E := by
      intro x hx
      by_contra hn
      have hNA : x ∉ A := fun h => hn (Or.inl h)
      have hNE : x ∉ E := fun h => hn (Or.inr h)
      have hk : edgeChartStripCount n s x ≤ k := by change ¬ k+1 ≤ edgeChartStripCount n s x at hNA; omega
      apply hx
      apply stripWeakFilteredTuple_mem_sector _ _ _ _ hk
      intro i hi
      have hb' : edgeChartPoint n x i ∈ edgeStripWindow s U V := by
        by_contra hc
        exact hNE ⟨i,hi,hc⟩
      exact ⟨⟨hb'.1.1,hb'.1.2.trans hUb⟩,⟨hb'.2.1,hb'.2.2.trans hVb⟩⟩
    change ((edgeChartProbability n a).map (edgeActualStripState n s)).real Cᶜ < ε
    rw [Measure.real,Measure.map_apply (measurable_edgeActualStripState n s) hBC]
    change (edgeChartProbability n a).real (edgeActualStripState n s ⁻¹' Cᶜ) < ε
    have hAK : (edgeChartProbability n a).real A < ε/2 := hnK
    exact ((measureReal_mono hSub).trans (measureReal_union_le A E)).trans_lt (by linarith)

#print axioms edgeActual_weakLaws_common_compact
end
end GinibreWall
