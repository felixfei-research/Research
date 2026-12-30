import ASEP1DActualRankEndpointSquareMesh
import ASEP1DRankCorrectedMeshHistoryError
import ASEP1DRankCorrectedMeshCross
import ASEP1DActualRankCorrectedCylinderMartingale
import ASEP1DRankStepSquareMeshIntegralLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
def actualRankCorrectedEndpointMesh (S:Finset ℤ) (F:LineCylinderSpace) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),(actualRankCorrectedEndpoint S F (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-actualRankCorrectedEndpoint S F (rankMeshTime s (rankMeshWidth s t n) i) a)^2
theorem actualRankCorrectedEndpoint_memLp (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (t:NNReal):MemLp (actualRankCorrectedEndpoint S F t) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨C,hC⟩:=F.2.2.1
  have hF:Measurable (F.1:(ℤ→Bool)→ℝ):=F.2.1
  have hM:Measurable (fun a=>F.1 (lineObserved true S a t)):=by
    change Measurable (F.1 ∘ (fun a=>lineObserved true S a t))
    exact hF.comp ((lineObserved_adapted true S t).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  exact (actualRankAdapted_memLp S hS ρ hρ hρ1 p hp hpos t).add (MemLp.of_bound hM.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _))
theorem actualRankCorrectedEndpointMesh_integrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (s t:NNReal) (n:ℕ):Integrable (actualRankCorrectedEndpointMesh S F s t n) (pathLaw S ρ hρ hρ1 p hp):=by
  unfold actualRankCorrectedEndpointMesh
  apply integrable_finset_sum;intro i hi
  have H:MemLp (fun a=>actualRankCorrectedEndpoint S F (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-actualRankCorrectedEndpoint S F (rankMeshTime s (rankMeshWidth s t n) i) a) 2 _ :=
    (actualRankCorrectedEndpoint_memLp S hS ρ hρ hρ1 p hp hpos F _).sub (actualRankCorrectedEndpoint_memLp S hS ρ hρ hρ1 p hp hpos F _)
  exact (memLp_two_iff_integrable_sq H.aestronglyMeasurable).mp H
theorem actualRankCorrectedEndpointMesh_crossIdentity (S:Finset ℤ) (p:ℤ→ℝ) (F:LineCylinderSpace) (s t:NNReal) (n:ℕ)
    (hsmall:(8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    actualRankCorrectedEndpointMesh S F s t n a-actualRankCorrectedMesh S F s t n a=
      actualRankEndpointSquareMesh S s t n a-actualRankSquareMeshSum S s t n a+actualRankCorrectedCrossError S p (F.1 ∘ lineConfig) s t n a:=by
  unfold actualRankCorrectedEndpointMesh actualRankCorrectedMesh actualRankEndpointSquareMesh actualRankSquareMeshSum actualRankCorrectedCrossError
  rw [if_pos hsmall,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i hi
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have ht:τ (i+1)=τ i+d:=rankMeshTime_succ s d i
  change (actualRankCorrectedEndpoint S F (τ (i+1)) a-actualRankCorrectedEndpoint S F (τ i) a)^2-(actualRankCorrectedStep S F a (τ i) d)^2=_
  unfold actualRankCorrectedEndpoint actualRankCorrectedStep rankCorrectedStep actualRankStepSigned lineObserved envAt
  simp only [if_true,Function.comp_apply,rankMeshTime_succ,d,τ,asepFiniteRangeMarkedJointRegularization,Prod.fst]
  ring
#print axioms actualRankCorrectedEndpoint_memLp
#print axioms actualRankCorrectedEndpointMesh_integrable
#print axioms actualRankCorrectedEndpointMesh_crossIdentity
end
end ASEP1D
