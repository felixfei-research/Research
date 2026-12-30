import ASEP1DLineWeightedIncrement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4500000
theorem lineCylinder_history_change_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace)
    (C:ℝ) (hC:∀η,|(lineGeneratorLinear m S hS p hp L hL hZ F).1 η|≤C)
    (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    |(∫a in B,F.1 (lineObserved m S a (s+d)) ∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,F.1 (lineObserved m S a s) ∂pathLaw S ρ hρ hρ1 p hp)|≤C*(d:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  let g:=B.indicator (fun _=> (1:ℝ))
  have hB':MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE _ _ B hB
  have hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g:=stronglyMeasurable_const.indicator hB
  have hgI:Integrable g μ:=(integrable_const (1:ℝ)).indicator hB'
  have H:=lineObserved_shiftedWeightedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ F s d g hg hgI
  have he:∀f:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ,(fun a=>g a*f a)=B.indicator f:=by
    intro f;funext a
    by_cases ha:a∈B <;> simp [g,ha]
  simp_rw [he,integral_indicator hB'] at H
  rw [H,←Real.norm_eq_abs]
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  conv_rhs => rw [←sub_zero (d:ℝ),←abs_of_nonneg (sub_nonneg.mpr (show 0≤(d:ℝ) from d.2))]
  apply intervalIntegral.norm_integral_le_of_norm_le_const (C:=C)
  intro v hv
  have H1:=norm_integral_le_of_norm_le_const (μ:=μ.restrict B) (f:=fun a=>G.1 (lineObserved m S a (s+v.toNNReal))) (C:=C)
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _)
  have hM:(μ.restrict B).real Set.univ≤1:=by
    unfold Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    have hh:μ B≤1:=by simpa using (measure_mono (μ:=μ) (subset_univ B))
    rw [←ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ B) ENNReal.one_ne_top).mpr hh
  exact H1.trans (by nlinarith [mul_le_mul_of_nonneg_left hM hC0])
#print axioms lineCylinder_history_change_bound
end
end ASEP1D
