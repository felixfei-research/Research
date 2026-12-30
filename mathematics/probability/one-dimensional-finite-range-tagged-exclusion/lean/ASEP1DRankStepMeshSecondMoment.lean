import ASEP1DRankStepCrossBound
import ASEP1DNonnegativeMeshSecondMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankMeshTime (s d:NNReal) (i:ℕ):NNReal:=s+i*d
theorem rankMeshTime_succ (s d:NNReal) (i:ℕ):rankMeshTime s d (i+1)=rankMeshTime s d i+d:=by
  unfold rankMeshTime;push_cast;ring
theorem rankMeshTime_separated (s d:NNReal) (i j:ℕ) (h:i<j):rankMeshTime s d i+d≤rankMeshTime s d j:=by
  rw [←rankMeshTime_succ]
  unfold rankMeshTime
  gcongr
  exact Nat.succ_le_of_lt h
theorem actualRankStepAbs_mesh_secondMoment (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2) (n:ℕ):
    (∫a,(∑i∈Finset.range n,actualRankStepAbs S a (rankMeshTime s d i) d)^2 ∂pathLaw S ρ hρ hρ1 p hp)≤
      (n:ℝ)*rankStepBound S*rankStepMomentBound S p d+(n:ℝ)^2*(rankStepMomentBound S p d)^2:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hC:0≤rankStepMomentBound S p d:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  exact nonnegativeMeshSecondMoment (pathLaw S ρ hρ hρ1 p hp) n (fun i a=>actualRankStepAbs S a (rankMeshTime s d i) d)
    (fun i=>actualRankStepAbs_measurable S _ _) (rankStepBound S) (rankStepMomentBound S p d) hm hC
    (fun i a=>⟨abs_nonneg _,rankStepTest_bound S _ _⟩)
    (fun i _=>actualRankStepAbs_mean_bound S ρ hρ hρ1 p hp hpos _ d hd hsmall)
    (fun i j hij _=>by
      rw [pow_two]
      exact actualRankStepAbs_cross_bound S ρ hρ hρ1 p hp hpos _ d _ d (rankMeshTime_separated s d i j hij) hd hd hsmall hsmall)
#print axioms rankMeshTime_succ
#print axioms rankMeshTime_separated
#print axioms actualRankStepAbs_mesh_secondMoment
end
end ASEP1D
