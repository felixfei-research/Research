import ASEP1DGapGraphShift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem orderGraph_closedShift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (k:ℤ) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    (orderRerootHilbert ρ hρ hρ1 k a.1,orderRerootHilbert ρ hρ hρ1 k a.2)∈
      (lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure:=by
  let T:=orderRerootHilbert ρ hρ hρ1 k
  let G:=(lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure
  let Φ:=fun a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1=>(T a.1,T a.2)
  have hc:Continuous Φ:=(T.continuous.comp continuous_fst).prodMk (T.continuous.comp continuous_snd)
  have hclosed:IsClosed (Φ⁻¹'(G:Set _)):= (Submodule.isClosed_topologicalClosure _).preimage hc
  apply closure_minimal _ hclosed ha
  intro x hx
  obtain ⟨F,rfl⟩:=hx
  exact orderGraph_cylinderShift ρ hρ hρ1 S hS p hp L hL hZ k F
theorem orderGraph_closedDifference (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (k:ℤ) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    (orderRerootHilbert ρ hρ hρ1 k a.1-a.1,orderRerootHilbert ρ hρ hρ1 k a.2-a.2)∈
      (lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure:=
  Submodule.sub_mem _ (orderGraph_closedShift ρ hρ hρ1 S hS p hp L hL hZ k a ha) ha
#print axioms orderGraph_closedShift
#print axioms orderGraph_closedDifference
end
end ASEP1D
