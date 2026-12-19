import QuantumDotC2Comparison
open Filter Topology Set MeasureTheory
namespace QuantumDotC2

variable {U : Type*}

structure ActualChartSpectrum (T : PhysicalDiskTrials U) (w : PositiveWeights T.coordinates)
    (a val : ℝ) where
  GraphDomain : Type
  fromPulledH1 : U → GraphDomain
  physicalVolume : Measure ℂ
  physicalBoundary : Measure ℂ
  scalarField : GraphDomain → ℂ → ℂ
  traceField : GraphDomain → ℂ → ℂ
  dbarField : GraphDomain → ℂ → ℂ
  original_graph_minimum : ∀ G,
    val ≤ (4*(∫ z, ‖dbarField G z‖^2 ∂physicalVolume) +
      a*(∫ z, ‖traceField G z‖^2 ∂physicalBoundary)) /
      (∫ z, ‖scalarField G z‖^2 ∂physicalVolume)
  minimizing_H1_mode : ∃ u : U, val =
    (4*(∫ z, ‖dbarField (fromPulledH1 u) z‖^2 ∂physicalVolume) +
      a*(∫ z, ‖traceField (fromPulledH1 u) z‖^2 ∂physicalBoundary)) /
      (∫ z, ‖scalarField (fromPulledH1 u) z‖^2 ∂physicalVolume)
  conformal_dbar_energy : ∀ u,
    (∫ z, ‖dbarField (fromPulledH1 u) z‖^2 ∂physicalVolume) =
      ∫ z, ‖T.dbar u z‖^2 ∂T.volume
  conformal_boundary_measure : ∀ u,
    (∫ z, ‖traceField (fromPulledH1 u) z‖^2 ∂physicalBoundary) =
      ∫ z, w.boundaryFactor z*‖T.trace u z‖^2 ∂T.boundary
  conformal_area_measure : ∀ u,
    (∫ z, ‖scalarField (fromPulledH1 u) z‖^2 ∂physicalVolume) =
      ∫ z, (w.volumeFactor z)^2*‖T.trial u z‖^2 ∂T.volume

noncomputable def ActualChartSpectrum.realization (T : PhysicalDiskTrials U)
    (w : PositiveWeights T.coordinates) {a val : ℝ}
    (G : ActualChartSpectrum T w a val) :
    GraphRayleighRealization T.coordinates w a val where
  Domain := G.GraphDomain
  graphQuotient g :=
    (4*(∫ z, ‖G.dbarField g z‖^2 ∂G.physicalVolume) +
      a*(∫ z, ‖G.traceField g z‖^2 ∂G.physicalBoundary)) /
      (∫ z, ‖G.scalarField g z‖^2 ∂G.physicalVolume)
  fromH1 := G.fromPulledH1
  physical_eq := by
    obtain ⟨u,hu⟩ := G.minimizing_H1_mode
    have hval : val ∈ range (fun g =>
      (4*(∫ z, ‖G.dbarField g z‖^2 ∂G.physicalVolume) +
        a*(∫ z, ‖G.traceField g z‖^2 ∂G.physicalBoundary)) /
        (∫ z, ‖G.scalarField g z‖^2 ∂G.physicalVolume)) := ⟨G.fromPulledH1 u,hu.symm⟩
    have hl : ∀ x ∈ range (fun g =>
      (4*(∫ z, ‖G.dbarField g z‖^2 ∂G.physicalVolume) +
        a*(∫ z, ‖G.traceField g z‖^2 ∂G.physicalBoundary)) /
        (∫ z, ‖G.scalarField g z‖^2 ∂G.physicalVolume)), val ≤ x := by
      rintro _ ⟨v,rfl⟩
      exact G.original_graph_minimum v
    exact le_antisymm (le_csInf ⟨val,hval⟩ hl) (csInf_le ⟨val,hl⟩ hval)
  graph_bottom_admissible := G.original_graph_minimum
  pullback_formula := fun u => by
    rw [G.conformal_dbar_energy,G.conformal_boundary_measure,G.conformal_area_measure]
    rfl
  min_preserved := by
    obtain ⟨u,hu⟩ := G.minimizing_H1_mode
    exact ⟨u,hu.symm⟩

theorem actual_c2_scalar_faber_krahn [Nonempty U]
    (T : PhysicalDiskTrials U) [IsFiniteMeasure T.coordinates.volume]
    (hμ : 0 < T.coordinates.volume.real Set.univ)
    (D : ℂ→ℂ) (hD : ContinuousOn D closedDisk) (hDm : Measurable D)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hB : ∀ z ∈ closedDisk, m ≤ ‖D z‖ ∧ ‖D z‖ ≤ M)
    (hVol : ∀ᵐ z ∂T.coordinates.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂T.coordinates.boundary, z ∈ closedDisk)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 1)) (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1)
    {a : ℝ} (ha : 0 < a) (scalar disk : ℕ → ℝ) (scalarLimit diskLimit : ℝ)
    (onExhaustion : ∀ n, ActualChartSpectrum T
      (conformalWeights T.coordinates D hDm (hr0 n) (hr1 n) hm hB hVol hBd) a (scalar n))
    (onLimit : ActualChartSpectrum T
      (conformalWeights T.coordinates D hDm zero_lt_one le_rfl hm hB hVol hBd) a scalarLimit)
    (onDisk : ∀ n, ActualChartSpectrum T
      (diskScaleWeights T.coordinates (matchedRadius T.coordinates D (r n))
        (matched_radius_positive T.coordinates hμ D hDm (hr0 n) (hr1 n) hm hB hVol)) a (disk n))
    (onMatchedDisk : ActualChartSpectrum T
      (diskScaleWeights T.coordinates (matchedRadius T.coordinates D 1)
        (matched_radius_positive T.coordinates hμ D hDm zero_lt_one le_rfl hm hB hVol)) a diskLimit)
    (smoothComparison : ∀ n, disk n ≤ scalar n) :
    Tendsto scalar atTop (𝓝 scalarLimit) ∧ Tendsto disk atTop (𝓝 diskLimit) ∧
      diskLimit ≤ scalarLimit :=
  c2_scalar_rayleigh_inequality T hμ D hD hDm hm hM hB hVol hBd r hr hr0 hr1 ha
    scalar disk scalarLimit diskLimit
    (fun n => (onExhaustion n).realization T _) (onLimit.realization T _)
    (fun n => (onDisk n).realization T _) (onMatchedDisk.realization T _) smoothComparison

end QuantumDotC2
