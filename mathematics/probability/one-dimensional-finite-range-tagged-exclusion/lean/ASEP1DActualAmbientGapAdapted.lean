import ASEP1DActualOrderLabelProcess
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def actualRankIntegerAdapted (S:Finset ℤ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℤ:=
  ⌊actualRankAdapted S t a⌋
def actualAmbientOrderEnvAdapted (S:Finset ℤ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℤ→Bool:=
  orderReroot (envAt S a t) (-actualRankIntegerAdapted S t a)
def actualAmbientGapAdapted (S:Finset ℤ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℤ→ℕ:=
  gapSequence (actualAmbientOrderEnvAdapted S t a)
theorem actualRankIntegerAdapted_measurable (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (actualRankIntegerAdapted S t):=by
  exact (Int.floor_mono (R:=ℝ)).measurable.comp (actualRankAdapted_measurable S t).measurable
theorem actualAmbientOrderEnvAdapted_measurable (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (actualAmbientOrderEnvAdapted S t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  exact orderReroot_variable_measurable (fun a=>envAt S a t) (fun a=> -actualRankIntegerAdapted S t a)
    (lineConfig_measurable.comp (measurable_fst.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t t le_rfl)))
    (actualRankIntegerAdapted_measurable S t).neg
theorem actualAmbientGapAdapted_measurable (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (actualAmbientGapAdapted S t):=by
  exact gapSequence_measurable.comp (actualAmbientOrderEnvAdapted_measurable S t)
theorem actualRankIntegerAdapted_exactAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualRankIntegerAdapted S t a=actualOrderRank S a t:=by
  filter_upwards [actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha h0
  intro t;unfold actualRankIntegerAdapted;rw [ha t,h0,sub_zero,Int.floor_intCast]
theorem actualAmbientGapAdapted_exactAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀j:ℤ,actualAmbientGapAdapted S t a j=actualAmbientGap S a t j:=by
  filter_upwards [actualRankIntegerAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
  intro t j;unfold actualAmbientGapAdapted actualAmbientOrderEnvAdapted actualAmbientGap actualAmbientOrderEnv
  rw [ha t]
#print axioms actualRankIntegerAdapted_measurable
#print axioms actualAmbientOrderEnvAdapted_measurable
#print axioms actualAmbientGapAdapted_measurable
#print axioms actualRankIntegerAdapted_exactAllAE
#print axioms actualAmbientGapAdapted_exactAllAE
end
end ASEP1D
