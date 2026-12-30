import ASEPGenericJ1HorizonFamilyMetric
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1RationalGridSet:Set ASEPJ1Path:=
  ⋃n:ℕ,Set.range (fun q:Fin (2^n+1)×Fin 2→ℚ=>asepJ1FiniteGridMap n (fun i=>(q i:ℝ)))
theorem asepJ1RationalGridSetCountable:asepJ1RationalGridSet.Countable:=
  Set.countable_iUnion fun n=>Set.countable_range _
theorem asepJ1CadlagSubsetRationalClosure:{x:ASEPJ1Path|asepJ1Cadlag x}⊆closure asepJ1RationalGridSet:=by
  intro x hx
  let y:ASEPJ1CadlagPath:=⟨x,hx⟩
  rw [Metric.mem_closure_iff]
  intro e he
  obtain ⟨n,hn⟩:=((Metric.tendsto_nhds.1 (asepJ1CadlagDyadicStepLimit y)) (e/2) (by positivity)).exists
  let V:=asepJ1CadlagGrid n y
  have hq(i:Fin (2^n+1)×Fin 2):∃q:ℚ,|V i-(q:ℝ)|<e/4:=by
    obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show V i-e/4<V i+e/4 by linarith)
    exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose q hq using hq
  let z:=asepJ1FiniteGridMap n (fun i=>(q i:ℝ))
  have hz:z∈asepJ1RationalGridSet:=Set.mem_iUnion.mpr ⟨n,⟨q,rfl⟩⟩
  refine ⟨z,hz,?_⟩
  have hd:dist (asepJ1FiniteGridMap n V) z≤e/4:=by
    have hV:dist V (fun i=>(q i:ℝ))≤e/4:=(dist_pi_le_iff (by positivity)).mpr fun i=>by rw [Real.dist_eq];exact (hq i).le
    exact ((asepJ1FiniteGridMapLipschitz n).dist_le_mul _ _).trans (by simpa using hV)
  have heq:asepJ1FiniteGridMap n V=asepJ1FloorStep n x:=rfl
  rw [heq] at hd
  rw [dist_comm] at hn
  exact (dist_triangle x (asepJ1FloorStep n x) z).trans_lt (by linarith)
instance asepJ1CadlagSeparableSpace :SeparableSpace ASEPJ1CadlagPath:=
  (asepJ1RationalGridSetCountable.isSeparable.closure.mono asepJ1CadlagSubsetRationalClosure).separableSpace
theorem asepJ1CadlagSecondCountable:SecondCountableTopology ASEPJ1CadlagPath:=inferInstance
#print axioms asepJ1RationalGridSetCountable
#print axioms asepJ1CadlagSubsetRationalClosure
#print axioms asepJ1CadlagSeparableSpace
#print axioms asepJ1CadlagSecondCountable
end
end ASEPTwoPin
