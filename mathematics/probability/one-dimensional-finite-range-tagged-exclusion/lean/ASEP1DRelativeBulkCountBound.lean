import ASEP1DRelativeBulkRateHistoryError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def relativeBulkStepMomentBound (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (d:NNReal):ℝ:=(d:ℝ)*p w+relativeBulkTaylorConstant S p b w*(d:ℝ)^2
theorem relativeBulkCount_transition_bound (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (hb:b≠0) (hw:w∈S)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)) (d:NNReal) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2):
    (∫v,relativeBulkCountTest S b w u v ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) (d:ℝ) d.2 u)≤relativeBulkStepMomentBound S p b w d:=by
  have H:=relativeBulkCount_transition_firstOrder S hS p hp b w hb hw u (d:ℝ) d.2 hsmall
  have hR:=relativeBulkRate_bound p hp b w (lineConfig u.1)
  have hR':relativeBulkRate p b w (lineConfig u.1)≤p w:=(le_abs_self _).trans hR
  unfold relativeBulkStepMomentBound
  have H1:((∫v,relativeBulkCountTest S b w u v ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) (d:ℝ) d.2 u)-(d:ℝ)*relativeBulkRate p b w (lineConfig u.1))≤relativeBulkTaylorConstant S p b w*(d:ℝ)^2:=(le_abs_self _).trans H
  have H2: (d:ℝ)*relativeBulkRate p b w (lineConfig u.1)≤(d:ℝ)*p w:=mul_le_mul_of_nonneg_left hR' d.2
  linarith
theorem relativeBulkCount_history_bound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    (∫a in B,relativeBulkCountTest S b w (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d)) ∂pathLaw S ρ hρ hρ1 p hp)≤
      relativeBulkStepMomentBound S p b w d*(pathLaw S ρ hρ hρ1 p hp).real B:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let f:=fun z:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D=>relativeBulkCountTest S b w z.1 z.2
  let C:=relativeBulkStepMomentBound S p b w d
  have hC:0≤C:=add_nonneg (mul_nonneg d.2 (hp w)) (mul_nonneg (relativeBulkTaylorConstant_nonneg S p b w) (sq_nonneg _))
  have H:=asepFiniteRangeMarkedHistoryPairNonnegativeBound D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d hd B hB f (fun _=>C)
    (relativeBulkCountTest_jointMeasurable S b w) measurable_const (1+C)
    (fun z=>⟨relativeBulkCountTest_nonneg S b w z.1 z.2,((le_abs_self _).trans (relativeBulkCountTest_bound S b w z.1 z.2)).trans (le_add_of_nonneg_right hC)⟩)
    (fun u=>⟨hC,le_add_of_nonneg_left (by norm_num)⟩)
    (fun u=>relativeBulkCount_transition_bound S hS p hp b w hb hw u d hsmall)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at H
  exact H
def actualRelativeBulkStep (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal):ℝ:=
  relativeBulkCountTest S b w (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))
theorem actualRelativeBulkStep_measurable (S:Finset ℤ) (b w:ℤ) (s d:NNReal):Measurable (fun a=>actualRelativeBulkStep S b w a s d):=
  (relativeBulkCountTest_jointMeasurable S b w).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))
theorem actualRelativeBulkStep_mean_bound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2):
    (∫a,actualRelativeBulkStep S b w a s d ∂pathLaw S ρ hρ hρ1 p hp)≤relativeBulkStepMomentBound S p b w d:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=relativeBulkCount_history_bound S hS ρ hρ hρ1 p hp hpos b w hb hw s d hd hsmall univ (asepFiniteRangeMarkedPastEventsUniv _ _)
  simpa [actualRelativeBulkStep,Measure.real,Measure.restrict_univ] using H
#print axioms relativeBulkCount_transition_bound
#print axioms relativeBulkCount_history_bound
#print axioms actualRelativeBulkStep_measurable
#print axioms actualRelativeBulkStep_mean_bound
end
end ASEP1D
