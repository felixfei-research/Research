import QuantumDotActualChart
import QuantumDotDiracCurve

open Set MeasureTheory Metric Filter Topology

noncomputable section
namespace QuantumDotRigidity
open QuantumDotC2

/-- The chart/form identifications of the existing scalar comparison,
for the actual domain and its one fixed equal-area disk. -/
structure ActualC2ChartFamily {U : Type} (T : PhysicalDiskTrials U)
    [IsFiniteMeasure T.coordinates.volume] (H : ConformalChart)
    (hμ : 0 < T.coordinates.volume.real Set.univ)
    {m M : ℝ} (hm : 0<m) (hB : ∀ z ∈ closedDisk, m≤‖H.D z‖ ∧ ‖H.D z‖≤M)
    (hVol : ∀ᵐ z ∂T.coordinates.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂T.coordinates.boundary, z ∈ closedDisk)
    (Ω : Set ℂ) (scalarBottom diskBottom : ℝ → ℝ) where
  image : H.F '' openDisk = Ω
  positiveArea : volume Ω =
    ENNReal.ofReal (matchedRadius T.coordinates H.D 1)^2 * NNReal.pi
  scalarOnExhaustion : ℝ → ℕ → ℝ
  diskOnExhaustion : ℝ → ℕ → ℝ
  onExhaustion : ∀ a, 0<a → ∀ n, ActualChartSpectrum T
    (conformalWeights T.coordinates H.D H.extensionMeasurable (exhaustionRadius_range n).1
      (exhaustionRadius_range n).2.le hm hB hVol hBd) a (scalarOnExhaustion a n)
  onLimit : ∀ a, 0<a → ActualChartSpectrum T
    (conformalWeights T.coordinates H.D H.extensionMeasurable zero_lt_one le_rfl hm hB hVol hBd)
      a (scalarBottom a)
  onDisks : ∀ a, 0<a → ∀ n, ActualChartSpectrum T
    (diskScaleWeights T.coordinates (matchedRadius T.coordinates H.D (exhaustionRadius n))
      (matched_radius_positive T.coordinates hμ H.D H.extensionMeasurable
        (exhaustionRadius_range n).1 (exhaustionRadius_range n).2.le hm hB hVol)) a
      (diskOnExhaustion a n)
  onMatchedDisk : ∀ a, 0<a → ActualChartSpectrum T
    (diskScaleWeights T.coordinates (matchedRadius T.coordinates H.D 1)
      (matched_radius_positive T.coordinates hμ H.D H.extensionMeasurable zero_lt_one le_rfl hm hB hVol))
    a (diskBottom a)
  domainVolume : ∀ a (ha : 0<a), (onLimit a ha).physicalVolume = volume.restrict Ω
  diskVolume : ∀ a (ha : 0<a), (onMatchedDisk a ha).physicalVolume =
    volume.restrict (ball 0 (matchedRadius T.coordinates H.D 1))
  smoothComparison : ∀ a, 0<a → ∀ n, diskOnExhaustion a n ≤ scalarOnExhaustion a n

/-- The exact domain and disk share the radius fixed by the conformal
area integral. Equality input is the credited regular-latitude conclusion
of the sphere-map coarea proof, not ambient shape or spectral ordering. -/
theorem original_c2_scalar_and_dirac_strict_faber_krahn
    {U : Type} [Nonempty U] (T : PhysicalDiskTrials U) [IsFiniteMeasure T.coordinates.volume]
    (H : ConformalChart) (hμ : 0 < T.coordinates.volume.real Set.univ)
    {m M : ℝ} (hm : 0<m) (hM : 0≤M)
    (hB : ∀ z ∈ closedDisk, m≤‖H.D z‖ ∧ ‖H.D z‖≤M)
    (hVol : ∀ᵐ z ∂T.coordinates.volume, z ∈ closedDisk)
    (hBd : ∀ᵐ z ∂T.coordinates.boundary, z ∈ closedDisk)
    (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (S : ScalarGraphCurve Ω)
    (SD : ScalarGraphCurve (ball 0 (matchedRadius T.coordinates H.D 1)))
    (C : ActualC2ChartFamily T H hμ hm hB hVol hBd Ω S.bottom SD.bottom)
    (L : DiracFirstBranch S) (LD : DiracFirstBranch SD)
    (sphericalEqualityCase : ∀ a, 0<a → SD.bottom a = S.bottom a →
      Nonempty (RegularDiskLevels Ω)) :
      (∀ a, 0<a → SD.bottom a ≤ S.bottom a ∧
        (SD.bottom a = S.bottom a →
          ∃ c, Ω = ball c (matchedRadius T.coordinates H.D 1))) ∧
      (∀ θ m, -(Real.pi/2)<θ → θ<Real.pi/2 → 0≤m →
        LD.first θ m ≤ L.first θ m ∧
        (LD.first θ m = L.first θ m →
          ∃ c, Ω = ball c (matchedRadius T.coordinates H.D 1))) := by
  let R := matchedRadius T.coordinates H.D 1
  have hR : 0<R := matched_radius_positive T.coordinates hμ H.D H.extensionMeasurable
    zero_lt_one le_rfl hm hB hVol
  have hs a (ha : 0<a) : SD.bottom a ≤ S.bottom a := by
    exact (conformal_exhaustion_c2_scalar_inequality T hμ H hm hM hB hVol hBd ha
      (C.scalarOnExhaustion a) (C.diskOnExhaustion a) (S.bottom a) (SD.bottom a)
      (C.onExhaustion a ha) (C.onLimit a ha) (C.onDisks a ha) (C.onMatchedDisk a ha)
      (C.smoothComparison a ha)).2.2.2
  have hr a (ha : 0<a) (heq : SD.bottom a = S.bottom a) : ∃ c, Ω = ball c R := by
    obtain ⟨Fl⟩ := sphericalEqualityCase a ha heq
    exact disk_of_regular_latitudes hΩ R hR C.positiveArea Fl
  refine ⟨fun a ha => ⟨hs a ha, hr a ha⟩, fun θ m hl hu hm' => ?_⟩
  obtain ⟨hcmp,heqTransfer⟩ := dirac_comparison_with_equal_area_scalar S SD L LD hs hl hu hm'
  refine ⟨hcmp, fun heq => hr _ ?_ (heqTransfer heq)⟩
  exact mul_pos (by linarith [LD.aboveMass θ m hl hu hm']) (slope_pos θ hl hu)

#print axioms original_c2_scalar_and_dirac_strict_faber_krahn
end QuantumDotRigidity
