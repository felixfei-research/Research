import QuantumDotDiskForms
open Filter Topology Set MeasureTheory Metric
namespace QuantumDotC2

variable {U : Type*}

structure PhysicalDiskTrials (U : Type*) where
  volume : Measure ℂ
  boundary : Measure ℂ
  trial : U → ℂ → ℂ
  trace : U → ℂ → ℂ
  dbar : U → ℂ → ℂ
  trialLp : ∀ u, Integrable (fun z => ‖trial u z‖^2) volume
  traceLp : ∀ u, Integrable (fun z => ‖trace u z‖^2) boundary
  derivativeLp : ∀ u, Integrable (fun z => ‖dbar u z‖^2) volume
  nonzero_mass : ∀ u, 0 < ∫ z, ‖trial u z‖^2 ∂volume

noncomputable def PhysicalDiskTrials.coordinates (T : PhysicalDiskTrials U) :
    DiskCoordinates U ℂ ℂ where
  volume := T.volume
  boundary := T.boundary
  bulkDensity u z := ‖T.trial u z‖^2
  traceDensity u z := ‖T.trace u z‖^2
  dbarDensity u z := ‖T.dbar u z‖^2
  bulk_nonneg _ := Eventually.of_forall fun _ => sq_nonneg _
  trace_nonneg _ := Eventually.of_forall fun _ => sq_nonneg _
  dbar_nonneg _ := Eventually.of_forall fun _ => sq_nonneg _
  bulk_integrable := T.trialLp
  trace_integrable := T.traceLp
  dbar_integrable := T.derivativeLp
  bulk_mass_pos := T.nonzero_mass

structure GraphRayleighRealization (C : DiskCoordinates U ℂ ℂ)
    (w : PositiveWeights C) (a : ℝ) (physicalBottom : ℝ) where
  Domain : Type*
  graphQuotient : Domain → ℝ
  fromH1 : U → Domain
  physical_eq : physicalBottom = sInf (range graphQuotient)
  graph_bottom_admissible : ∀ g, physicalBottom ≤ graphQuotient g
  pullback_formula : ∀ u, graphQuotient (fromH1 u) = quotient C w a u
  min_preserved : ∃ u : U, graphQuotient (fromH1 u) = physicalBottom

theorem graph_bottom_same_trial_infimum [Nonempty U]
    (C : DiskCoordinates U ℂ ℂ) (w : PositiveWeights C) {a v : ℝ}
    (ha : 0 ≤ a) (H : GraphRayleighRealization C w a v) :
    v = bottom C w a := by
  have hb : BddBelow (range (quotient C w a)) :=
    ⟨0,by rintro _ ⟨u,rfl⟩; exact quot_nonneg C w ha u⟩
  refine le_antisymm ?_ ?_
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    rw [← H.pullback_formula]
    exact H.graph_bottom_admissible (H.fromH1 u)
  · obtain ⟨u,hu⟩ := H.min_preserved
    rw [← hu,H.pullback_formula]
    exact csInf_le hb (mem_range_self u)

theorem disc_bottom_radius_continuity [Nonempty U]
    (C : DiskCoordinates U ℂ ℂ) (R : ℕ→ℝ) (R₀ : ℝ)
    (hR : ∀ n, 0 < R n) (hR₀ : 0 < R₀) (h : Tendsto R atTop (𝓝 R₀))
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => bottom C (diskScaleWeights C (R n) (hR n)) a) atTop
      (𝓝 (bottom C (diskScaleWeights C R₀ hR₀) a)) := by
  apply weighted_bottom_tendsto C _ _ _ ha
  intro ε hε
  refine ((Metric.tendsto_nhds.1 h) (ε*R₀) (by positivity)).mono ?_
  intro n hn
  rw [Real.dist_eq] at hn
  have hb := abs_lt.mp hn
  constructor <;> apply Eventually.of_forall <;> intro z <;>
    exact ⟨by change (1-ε)*R₀ ≤ R n; nlinarith only [hb.1],
      by change R n ≤ (1+ε)*R₀; nlinarith only [hb.2]⟩

theorem matched_radius_positive
    (C : DiskCoordinates U ℂ ℂ) [IsFiniteMeasure C.volume]
    (hμ : 0 < C.volume.real Set.univ) (D : ℂ→ℂ) (hDm : Measurable D)
    {r m M : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hm : 0 < m)
    (hB : ∀ z ∈ closedDisk, m ≤ ‖D z‖ ∧ ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂C.volume, z ∈ closedDisk) :
    0 < matchedRadius C D r :=
  Real.sqrt_pos.2 (div_pos (conformal_area_pos C hμ D hDm hr0 hr1 hm hB hVol) Real.pi_pos)

theorem c2_scalar_rayleigh_inequality [Nonempty U]
    (T : PhysicalDiskTrials U) [IsFiniteMeasure T.coordinates.volume]
    (hμ : 0 < T.coordinates.volume.real Set.univ)
    (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk) (hDm : Measurable D)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hB : ∀ z ∈ closedDisk, m ≤ ‖D z‖ ∧ ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂T.coordinates.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂T.coordinates.boundary, z ∈ closedDisk)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 1)) (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1)
    {a : ℝ} (ha : 0 < a) (scalar disk : ℕ → ℝ) (scalarLimit diskLimit : ℝ)
    (onExhaustion : ∀ n, GraphRayleighRealization T.coordinates
      (conformalWeights T.coordinates D hDm (hr0 n) (hr1 n) hm hB hVol hBd) a (scalar n))
    (onLimit : GraphRayleighRealization T.coordinates
      (conformalWeights T.coordinates D hDm zero_lt_one le_rfl hm hB hVol hBd) a scalarLimit)
    (onDisk : ∀ n, GraphRayleighRealization T.coordinates
      (diskScaleWeights T.coordinates (matchedRadius T.coordinates D (r n))
        (matched_radius_positive T.coordinates hμ D hDm (hr0 n) (hr1 n) hm hB hVol)) a (disk n))
    (onMatchedDisk : GraphRayleighRealization T.coordinates
      (diskScaleWeights T.coordinates (matchedRadius T.coordinates D 1)
        (matched_radius_positive T.coordinates hμ D hDm zero_lt_one le_rfl hm hB hVol)) a diskLimit)
    (smoothComparison : ∀ n, disk n ≤ scalar n) :
    Tendsto scalar atTop (𝓝 scalarLimit) ∧ Tendsto disk atTop (𝓝 diskLimit) ∧
      diskLimit ≤ scalarLimit := by
  let C := T.coordinates
  let w := conformalWeights C D hDm zero_lt_one le_rfl hm hB hVol hBd
  let w' n := conformalWeights C D hDm (hr0 n) (hr1 n) hm hB hVol hBd
  have hn : ∀ z ∈ closedDisk, D z ≠ 0 :=
    fun z hz => norm_pos_iff.1 (hm.trans_le (hB z hz).1)
  have hwt : Tendsto (fun n => bottom C (w' n) a) atTop (𝓝 (bottom C w a)) :=
    weighted_bottom_tendsto C _ _ atTop ha.le
      (conformal_weight_close_on_disk C D hD hn hDm hm hB hVol hBd atTop r hr hr0 hr1)
  have hs : Tendsto scalar atTop (𝓝 scalarLimit) := by
    rw [graph_bottom_same_trial_infimum _ _ ha.le onLimit]
    apply hwt.congr
    intro n
    exact (graph_bottom_same_trial_infimum _ _ ha.le (onExhaustion n)).symm
  let R n := matchedRadius C D (r n)
  let R₀ := matchedRadius C D 1
  have hR n : 0 < R n := matched_radius_positive C hμ D hDm (hr0 n) (hr1 n) hm hB hVol
  have hR₀ : 0 < R₀ := matched_radius_positive C hμ D hDm zero_lt_one le_rfl hm hB hVol
  have ht : Tendsto R atTop (𝓝 R₀) :=
    matched_radius_tendsto C D hD hDm hM (fun z hz => (hB z hz).2) hVol r hr hr0 hr1
  have hD' := disc_bottom_radius_continuity C R R₀ hR hR₀ ht ha.le
  have hd : Tendsto disk atTop (𝓝 diskLimit) := by
    rw [graph_bottom_same_trial_infimum _ _ ha.le onMatchedDisk]
    apply hD'.congr
    intro n
    exact (graph_bottom_same_trial_infimum _ _ ha.le (onDisk n)).symm
  exact ⟨hs,hd,le_of_tendsto_of_tendsto' hd hs smoothComparison⟩
end QuantumDotC2
