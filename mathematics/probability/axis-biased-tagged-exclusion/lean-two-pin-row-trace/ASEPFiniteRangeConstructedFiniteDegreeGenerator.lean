import ASEPFiniteRangeFiniteDegreeGeneratorCLM
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeDegreeGraphOutputDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure):actualDegreeAtMost (m+1) a.2:=by
  intro B hB
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|a.2 B=0}
  have hclosed:IsClosed K:=isClosed_eq ((actualPalmL2CoeffEval B).continuous.comp continuous_snd) continuous_const
  have hsub:(↑(asepFiniteRangeDegreeGraph ρ S p m):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    have hqm:actualDegreeAtMost m q.1:=hq.2
    obtain ⟨V,g,hG,rfl⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 S hS p hp hpos q hq.1
    exact asepFiniteRangeCylinderGeneratorDegreeBound ρ S hS p V m g hqm B hB
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem asepFiniteRangeFiniteDegreeActualGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (K:Submodule ℂ GlobalCloudL2)
    (hK:∀f:K,actualDegreeAtMost m f.1) (f:K):
    let v:=asepFiniteRangeFiniteDegreeGeneratorCLM ρ hρ hρ1 S hS p hp hpos m K hK f
    (f.1,v)∈asepFiniteRangeClosedGeneratorGraph ρ S p ∧ actualDegreeAtMost (m+1) v∧
    ‖v‖≤(26*((m+1:ℕ):ℝ)*(∑j∈S,|p j|))*‖f.1‖:=by
  let v:=asepFiniteRangeFiniteDegreeGeneratorCLM ρ hρ hρ1 S hS p hp hpos m K hK f
  have hv:=asepFiniteRangeFiniteDegreeGeneratorCLMGraph ρ hρ hρ1 S hS p hp hpos m K hK f
  exact ⟨asepFiniteRangeDegreeGraphClosedSubset ρ S p m hv,
    asepFiniteRangeDegreeGraphOutputDegree ρ hρ hρ1 S hS p hp hpos m (f.1,v) hv,
    asepFiniteRangeDegreeGraphNormBound ρ hρ hρ1 S hS p hp hpos m (f.1,v) hv⟩

#print axioms asepFiniteRangeDegreeGraphOutputDegree
#print axioms asepFiniteRangeFiniteDegreeActualGraph
end
end ASEPTwoPin
