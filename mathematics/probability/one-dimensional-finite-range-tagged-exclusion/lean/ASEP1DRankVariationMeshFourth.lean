import ASEP1DGenericFourthExpMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
theorem rankStepVariationMesh_fourthExpBound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2) (n:ℕ):
    (∫a,(1+rankStepVariationMesh S s d n a)^4∂pathLaw S ρ hρ hρ1 p hp)≤
      Real.exp ((n:ℝ)*fourthLinearConstant (rankStepBound S)*rankStepMomentBound S p d):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let B:=rankStepBound S
  let C:=rankStepMomentBound S p d
  have hB:0≤B:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState (embeddedSupport S)) default)
  have hC:0≤C:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  let Z:=rankStepVariationMesh S s d
  let X:=fun n a=>actualRankStepAbs S a (rankMeshTime s d n) d
  have hXB:∀i a,0≤X i a∧X i a≤B:=fun i a=>⟨abs_nonneg _,rankStepTest_bound S _ _⟩
  have hZB:∀i a,0≤Z i a∧Z i a≤(i:ℝ)*B:=fun i a=>⟨rankStepVariationMesh_nonneg S s d i a,rankStepVariationMesh_bound S s d i a⟩
  have h0:∀a,Z 0 a=0:=by intro a;simp [Z,rankStepVariationMesh]
  have hSucc:∀n a,Z (n+1) a=Z n a+X n a:=by intro n a;unfold Z rankStepVariationMesh;rw [Finset.sum_range_succ]
  exact genericMesh_fourthExpBound μ X Z (fun i=>actualRankStepAbs_measurable S _ _) (rankStepVariationMesh_measurable S s d) B C hB hC hXB hZB h0 hSucc (fun n=>rankStepVariationMesh_shiftedPowerWeighted S ρ hρ hρ1 p hp hpos s d hd hsmall n 4) n
#print axioms rankStepVariationMesh_fourthExpBound
end
end ASEP1D
