import MuellerNormalizedTensorEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace MuellerMartingale
noncomputable section
open MuellerPair
variable {Ω : Type*} [MeasurableSpace Ω]
variable {d : ℕ}

theorem one_particle_cutoff_bound (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    (K : Set (Euc d)) (hK : MeasurableSet K)
    (f : Euc d → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x∈K,1 ≤ f x) :
    ν K ≤ ENNReal.ofReal (∫ x,f x ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc)
    (Eventually.of_forall h0), ← lintegral_indicator_one hK]
  apply lintegral_mono
  intro x
  by_cases hx : x∈K
  · rw [Set.indicator_of_mem hx]
    change (1:ℝ≥0∞) ≤ ENNReal.ofReal (f x)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h1 x hx)
  · simp [Set.indicator_of_notMem hx]

theorem compact_ball_cutoff (R : ℝ) :
    ∃ f : Euc d → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
       (∀ x, 0 ≤ f x) ∧ (∀ x ∈ closedBall 0 R, f x = 1) := by
  let B : ContDiffBump (0:Euc d) := ⟨max (R+1) 1,max (R+1) 1+1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),lt_add_one _⟩
  refine ⟨B,B.contDiff,B.hasCompactSupport,B.nonneg',?_⟩
  exact fun x hx => B.one_of_mem_closedBall (closedBall_subset_closedBall
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)) hx)

theorem normalized_pair_law_measurable (μ : Measure Ω) [SFinite μ]
    (u : ℝ → Ω → Measure (Euc d))
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1)) :
    Measurable fun s => normalizedPairLaw μ (u s) :=
  (Measure.measurable_map _ (physicalToNormal d).measurable).comp
    (actual_pair_measure_jointly_measurable μ u hu)

theorem normalized_source_law_measurable (μ : Measure Ω) [SFinite μ]
    (u : ℝ → Ω → Measure (Euc d))
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1)) (p κ : ℝ) :
    Measurable fun s => (normalizedPairLaw μ (u s)).withDensity (actualPairSingular p κ) := by
  apply Measure.measurable_of_measurable_coe
  intro K hK
  simp_rw [withDensity_apply _ hK, ← lintegral_indicator hK]
  exact (Measure.measurable_lintegral ((actualPairSingular_measurable p κ).indicator hK)).comp
    (normalized_pair_law_measurable μ u hu)

theorem normalized_compact_preimage_bounded {K : Set (PairE (d:=d))} (hK : IsCompact K) :
    ∃ R : ℝ, physicalToNormal d ⁻¹' K ⊆ (closedBall 0 R) ×ˢ (closedBall 0 R) := by
  have hIso : Continuous fun x : PairE (d:=d) => ((physicalToNormal d).symm x) := by
    change Continuous (fun x : PairE (d:=d) => ((physicalPairIsometry d).symm x).ofLp)
    exact (WithLp.prod_continuous_ofLp 2 (Euc d) (Euc d)).comp (physicalPairIsometry d).symm.continuous
  have hc : IsCompact (physicalToNormal d ⁻¹' K) := by
    have he : physicalToNormal d ⁻¹' K = (physicalToNormal d).symm '' K := by
      ext z
      constructor
      · intro hz
        exact ⟨physicalToNormal d z,hz,(physicalToNormal d).symm_apply_apply z⟩
      · rintro ⟨w,hw,rfl⟩
        simpa only [Set.mem_preimage,MeasurableEquiv.apply_symm_apply] using hw
    rw [he]
    exact hK.image hIso
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Euc d)).1
    (hc.image continuous_fst).isBounded
  obtain ⟨s,hs⟩ := (Metric.isBounded_iff_subset_closedBall (0:Euc d)).1
    (hc.image continuous_snd).isBounded
  exact ⟨max r s,fun z hz => ⟨closedBall_subset_closedBall (le_max_left _ _) (hr ⟨z,hz,rfl⟩),
    closedBall_subset_closedBall (le_max_right _ _) (hs ⟨z,hz,rfl⟩)⟩⟩

structure ActualCutoffTests (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (u : ℝ → Ω → Measure (Euc d)) (p κ : ℝ) where
  chooseTest : ∀ f : Euc d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    (∀ x,0 ≤ f x) → ScalarTest μ T
  obs : ∀ f hf hc hpos s w, (chooseTest f hf hc hpos).obs w s = ∫ x,f x ∂u s w
  selfBracket : ∀ f hf hc hpos, ∀ᵐ w ∂μ,
    ENNReal.ofReal ((chooseTest f hf hc hpos).bracket w T) =
      ∫⁻ s, ∫⁻ z, physicalSingular p κ z * (ENNReal.ofReal (f z.1)*ENNReal.ofReal (f z.2))
        ∂(u s w).prod (u s w) ∂timeMeasure T

theorem actual_normalized_compact_masses
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w, IsLocallyFiniteMeasure (u s w)]
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1)) (p κ : ℝ)
    (D : ActualCutoffTests μ T u p κ) (K : Set (PairE (d:=d))) (hK : IsCompact K) :
    (∀ t∈Icc 0 T, normalizedPairLaw μ (u t) K < ⊤) ∧
    ((timeMeasure T).bind (fun s => normalizedPairLaw μ (u s))) K < ⊤ ∧
    ((timeMeasure T).bind (fun s => (normalizedPairLaw μ (u s)).withDensity (actualPairSingular p κ))) K < ⊤ := by
  obtain ⟨R,hR⟩ := normalized_compact_preimage_bounded hK
  obtain ⟨f,hf,hfc,hf0,hf1⟩ := compact_ball_cutoff (d:=d) R
  let A := D.chooseTest f hf hfc hf0
  let L : Set (Euc d) := closedBall 0 R
  have hL : MeasurableSet L := isClosed_closedBall.measurableSet
  have hCut : ∀ s ∈ Icc 0 T, ∀ᵐ w ∂μ, u s w L ≤ ENNReal.ofReal (A.obs w s) := by
    intro s _
    apply Eventually.of_forall
    intro w
    rw [D.obs f hf hfc hf0]
    exact one_particle_cutoff_bound (u s w) L hL f hf.continuous hfc hf0
      (fun x hx => by rw [hf1 x hx])
  have hVk : Measurable (physicalSingular (d:=d) p κ) := by
    rw [show physicalSingular (d:=d) p κ = actualPairSingular p κ ∘ physicalToNormal d by
      funext z; exact (physical_singular_coordinate_readout p κ z).symm]
    exact (actualPairSingular_measurable p κ).comp (physicalToNormal d).measurable
  have hK' := hK.isClosed.measurableSet
  have hPre := (physicalToNormal d).measurable hK'
  have hu' s : Measurable fun w => (u s w).prod (u s w) :=
    hu.comp (measurable_id.prodMk measurable_const)
  have hm := normalized_pair_law_measurable μ u hu
  have hms := normalized_source_law_measurable μ u hu p κ
  have hp := actual_pair_measure_jointly_measurable μ u hu
  have hps := actual_pair_source_measure_measurable μ u hu _ hVk
  refine ⟨?_,?_,?_⟩
  · intro t ht
    change ((physicalPairLaw μ (u t)).map (physicalToNormal d)) K < ⊤
    rw [Measure.map_apply (physicalToNormal d).measurable hK']
    exact (measure_mono hR).trans_lt (pair_rectangle_finite_from_cutoff_square μ (u t) (hu' t)
      L hL _ (A.obs_sq_fixed hT ht) (hCut t ht))
  · rw [Measure.bind_apply hK' hm.aemeasurable]
    have hT' := actual_pair_time_rectangle_finite μ T hT u hu L hL A hCut
    rw [Measure.bind_apply (hL.prod hL) hp.aemeasurable] at hT'
    apply lt_of_le_of_lt _ hT'
    apply lintegral_mono
    intro s
    change ((physicalPairLaw μ (u s)).map (physicalToNormal d)) K ≤ _
    rw [Measure.map_apply (physicalToNormal d).measurable hK']
    exact measure_mono hR
  · let q : Euc d × Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal (f z.1)*ENNReal.ofReal (f z.2)
    have hq : Measurable q := ((hf.continuous.measurable.comp measurable_fst).ennreal_ofReal).mul
      ((hf.continuous.measurable.comp measurable_snd).ennreal_ofReal)
    have hOne : ∀ z ∈ physicalToNormal d ⁻¹' K, 1 ≤ q z := by
      intro z hz
      have hz' := hR hz
      dsimp [q]
      rw [hf1 _ hz'.1,hf1 _ hz'.2]
      simp
    have hT' := actual_pair_time_source_finite μ T u hu _ q hVk hq
      (fun w => A.bracket w T) (A.bracketIntegrable T ⟨hT,le_rfl⟩)
      (D.selfBracket f hf hfc hf0) _ hPre hOne
    rw [Measure.bind_apply hPre hps.aemeasurable] at hT'
    rw [Measure.bind_apply hK' hms.aemeasurable]
    apply lt_of_le_of_lt _ hT'
    apply lintegral_mono
    intro s
    change (((physicalPairLaw μ (u s)).map (physicalToNormal d)).withDensity _) K ≤ _
    rw [← physical_singular_pushforward p κ,Measure.map_apply (physicalToNormal d).measurable hK']

#print axioms actual_normalized_compact_masses
#print axioms one_particle_cutoff_bound
#print axioms normalized_compact_preimage_bounded
end
end MuellerMartingale
