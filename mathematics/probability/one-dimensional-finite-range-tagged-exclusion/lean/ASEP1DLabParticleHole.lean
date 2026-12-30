import ASEP1DActualLabCylinderDynkin
import ASEP1DLinePalmProductMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 500000
def labComplement (η:ℤ→Bool):ℤ→Bool:=fun x=>!(η x)
theorem labComplement_measurable:Measurable labComplement:=by
  apply measurable_pi_lambda
  intro x
  exact (measurable_of_countable Bool.not).comp (measurable_pi_apply x)
def labTrajectory (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):NNReal→ℤ→Bool:=
  actualLabOccupation S a
def holeLabTrajectory (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):NNReal→ℤ→Bool:=
  fun t=>labComplement (actualLabOccupation S a t)
theorem labOccupation_measurable (S:Finset ℤ) (t:NNReal):
    Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>actualLabOccupation S a t):=
  (actualLabOccupation_adapted S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
theorem labTrajectory_measurable (S:Finset ℤ):Measurable (labTrajectory S):=by
  apply measurable_pi_iff.mpr
  intro t
  exact labOccupation_measurable S t
theorem holeLabTrajectory_measurable (S:Finset ℤ):Measurable (holeLabTrajectory S):=by
  apply measurable_pi_iff.mpr
  intro t
  exact labComplement_measurable.comp (labOccupation_measurable S t)
def reversedLineRate (p:ℤ→ℝ):ℤ→ℝ:=fun z=>p (-z)
def labMixtureLaw (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):Measure (NNReal→ℤ→Bool):=
  ENNReal.ofReal ρ • Measure.map (labTrajectory S) (pathLaw S ρ hρ hρ1 p hp)+
  ENNReal.ofReal (1-ρ) • Measure.map (holeLabTrajectory S) (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)))
theorem labMixtureLaw_probability (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    IsProbabilityMeasure (labMixtureLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsProbabilityMeasure (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))):=asepFiniteRangeMarkedRealTimeProbability _ _ _ _ _ _
  constructor
  simp only [labMixtureLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.map_apply (labTrajectory_measurable S) MeasurableSet.univ,Measure.map_apply (holeLabTrajectory_measurable S) MeasurableSet.univ,Set.preimage_univ,measure_univ,mul_one]
  rw [←ENNReal.ofReal_add hρ.le (by linarith:0≤1-ρ)]
  simp
theorem particleLabLaw_dominated (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ENNReal.ofReal ρ • Measure.map (labTrajectory S) (pathLaw S ρ hρ hρ1 p hp)≤labMixtureLaw S ρ hρ hρ1 p hp:=by
  unfold labMixtureLaw
  intro A
  rw [Measure.add_apply]
  exact le_self_add (α:=ℝ≥0∞)
#print axioms labComplement_measurable
#print axioms labOccupation_measurable
#print axioms labTrajectory_measurable
#print axioms holeLabTrajectory_measurable
#print axioms labMixtureLaw_probability
#print axioms particleLabLaw_dominated
end
end ASEP1D
