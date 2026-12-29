import ASEPFiniteRangeMarkedStationaryCountMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000
theorem asepFiniteRangeMarkedRawCountBracketMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (i j:{z:Site // z∈D}) (t:NNReal):
    (∫a,asepFiniteRangeMarkedRawCountBracket D p i j t a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      if i=j then (t:ℝ)*(p i*(1-ρ)) else 0:=by
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl]
    calc
      _=∫a,asepFiniteRangeMarkedIntegratedRate D p i 0 t a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=by
        apply integral_congr_ae
        filter_upwards [asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i t] with a ha
        simp [asepFiniteRangeMarkedRawCountBracket,ha]
      _=_:=asepFiniteRangeMarkedIntegratedRateMean D hD ρ hρ hρ1 p hp i 0 t
  · simp [asepFiniteRangeMarkedRawCountBracket,hij]

theorem asepFiniteRangeMarkedRawProductInitialZeroAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (i j:{z:Site // z∈D}):
    asepFiniteRangeMarkedRawProductMinusBracket D p i j 0=ᶠ[ae (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)] fun _=>0:=by
  filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p hp] with a ha
  simp [asepFiniteRangeMarkedRawProductMinusBracket,asepFiniteRangeMarkedCompensatedCount,
    asepFiniteRangeMarkedRawCountBracket,asepFiniteRangeMarkedAdaptedCumulativeRate,ha]

theorem asepFiniteRangeMarkedRawMartingaleCovarianceExact (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (i j:{z:Site // z∈D}) (t:NNReal):
    (∫a,asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      if i=j then (t:ℝ)*(p i*(1-ρ)) else 0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have H: (∫a,asepFiniteRangeMarkedRawProductMinusBracket D p i j t a ∂μ)=0:=by
    have he: (∫a,asepFiniteRangeMarkedRawProductMinusBracket D p i j 0 a ∂μ)=0:=by
      rw [integral_congr_ae (asepFiniteRangeMarkedRawProductInitialZeroAE D ρ hρ hρ1 p hp i j),integral_zero]
    have hm:= (asepFiniteRangeMarkedRawBracketProductMartingale D ρ hρ hρ1 p hp i j).2.2 0 t (zero_le _) Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hm
    exact hm.trans he
  unfold asepFiniteRangeMarkedRawProductMinusBracket at H
  have hI:Integrable (fun a=>asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a) μ:=
    (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i t).integrable_mul (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j t)
  have hB:Integrable (asepFiniteRangeMarkedRawCountBracket D p i j t) μ:=asepFiniteRangeMarkedRawCountBracketIntegrable D ρ hρ hρ1 p hp i j t
  rw [integral_sub hI hB] at H
  exact (sub_eq_zero.mp H).trans (asepFiniteRangeMarkedRawCountBracketMean D hD ρ hρ hρ1 p hp i j t)
#print axioms asepFiniteRangeMarkedRawCountBracketMean
#print axioms asepFiniteRangeMarkedRawProductInitialZeroAE
#print axioms asepFiniteRangeMarkedRawMartingaleCovarianceExact
end
end ASEPTwoPin
