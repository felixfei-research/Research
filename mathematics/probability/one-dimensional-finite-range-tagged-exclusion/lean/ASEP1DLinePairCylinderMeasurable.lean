import ASEP1DAmbientDifferenceEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem linePairCylinder_time_measurable (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace):
    Measurable (fun t:NNReal=>inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))):=by
  simp_rw [linePairOperator_pairCylinder]
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun a=>h (lineObserved m S a 0)
  have hg:Measurable g:=(Lp.stronglyMeasurable h).measurable.comp ((lineObserved_adapted m S 0).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>g a*F.1 (lineObserved m S a t)
  have hm:Measurable (Function.uncurry f):=(hg.comp measurable_fst).mul (F.2.1.comp (lineObserved_jointMeasurable m S))
  exact (StronglyMeasurable.integral_prod_left (μ:=μ) hm.stronglyMeasurable).measurable
theorem linePairCylinder_time_intervalIntegrable (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace) (t:NNReal):
    IntervalIntegrable (fun v:ℝ=>inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos v.toNNReal (lineCylinderToLp ρ hρ hρ1 F))) volume 0 (t:ℝ):=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  apply Integrable.of_bound ((linePairCylinder_time_measurable m S hS ρ hρ hρ1 p hp hpos h F).comp (show Measurable Real.toNNReal by fun_prop)).stronglyMeasurable.aestronglyMeasurable (‖h‖*‖lineCylinderToLp ρ hρ hρ1 F‖)
  exact Eventually.of_forall fun v=>by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos v.toNNReal _) (norm_nonneg _))
#print axioms linePairCylinder_time_measurable
#print axioms linePairCylinder_time_intervalIntegrable
end
end ASEP1D
