import ASEP1DLabInitialMixture
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labFillOrigin_mixture (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    ENNReal.ofReal ρ • Measure.map (labFillOrigin true) (palmMeasure ρ hρ hρ1)+
    ENNReal.ofReal (1-ρ) • Measure.map (labFillOrigin false) (palmMeasure ρ hρ hρ1)=palmMeasure ρ hρ hρ1:=by
  let ν:=palmMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure (Measure.map (labFillOrigin true) ν):=Measure.isProbabilityMeasure_map (labFillOrigin_measurable true).aemeasurable
  haveI:IsProbabilityMeasure (Measure.map (labFillOrigin false) ν):=Measure.isProbabilityMeasure_map (labFillOrigin_measurable false).aemeasurable
  haveI:IsProbabilityMeasure (ENNReal.ofReal ρ • Measure.map (labFillOrigin true) ν+ENNReal.ofReal (1-ρ) • Measure.map (labFillOrigin false) ν):=by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_add hρ.le (by linarith:0≤1-ρ)];simp
  apply linePatternExt
  intro A B hAB
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul, labFillOrigin_patternMass ρ hρ hρ1 _ A B hAB,patternMass ρ hρ hρ1 A B hAB]
  by_cases ha:0∈A
  · have hb:0∉B:=Finset.disjoint_left.mp hAB ha
    have hcard:A.card=(A.erase 0).card+1:=(Finset.card_erase_add_one ha).symm
    simp only [ha,hb,true_implies,false_implies, Bool.true_eq_false,Bool.false_eq_true, and_true, true_and, if_true,if_false,mul_zero, add_zero,Finset.erase_eq_of_notMem hb]
    rw [←ENNReal.ofReal_mul hρ.le,hcard,pow_succ]
    congr 1
    ring
  · by_cases hb:0∈B
    · have hcard:B.card=(B.erase 0).card+1:=(Finset.card_erase_add_one hb).symm
      simp only [ha,hb,true_implies,false_implies,Bool.true_eq_false,Bool.false_eq_true, and_true,true_and, if_true,if_false,mul_zero, zero_add,Finset.erase_eq_of_notMem ha]
      rw [←ENNReal.ofReal_mul (by linarith:0≤1-ρ),hcard,pow_succ]
      congr 1
      ring
    · simp [ha,hb,Finset.erase_eq_of_notMem ha,Finset.erase_eq_of_notMem hb,←add_mul,←ENNReal.ofReal_add hρ.le (by linarith:0≤1-ρ)]
theorem labMixture_initialLaw (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    Measure.map (fun ζ:NNReal→ℤ→Bool=>ζ 0) (labMixtureLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  unfold labMixtureLaw
  rw [Measure.map_add _ _ (measurable_pi_apply 0),Measure.map_smul,Measure.map_smul,
    Measure.map_map (measurable_pi_apply 0) (labTrajectory_measurable S),
    Measure.map_map (measurable_pi_apply 0) (holeLabTrajectory_measurable S)]
  change ENNReal.ofReal ρ • Measure.map (fun a=>actualLabOccupation S a 0) _+
    ENNReal.ofReal (1-ρ) • Measure.map (fun a=>labComplement (actualLabOccupation S a 0)) _=_
  rw [initialLab_particleLaw S hS ρ hρ hρ1 p hp,initialLab_holeLaw S hS ρ hρ hρ1 p hp,labFillOrigin_mixture]
#print axioms labFillOrigin_mixture
#print axioms labMixture_initialLaw
end
end ASEP1D
