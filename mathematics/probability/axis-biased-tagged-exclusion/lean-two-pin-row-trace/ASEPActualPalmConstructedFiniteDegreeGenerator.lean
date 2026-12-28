import ASEPActualPalmFullDegreeDomain
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmDegreeGraphOutputDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmDegreeGraph ρ p m).topologicalClosure):actualDegreeAtMost (m+1) a.2:=by
  intro B hB
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|a.2 B=0}
  have hclosed:IsClosed K:=isClosed_eq ((actualPalmL2CoeffEval B).continuous.comp continuous_snd) continuous_const
  have hsub:(↑(actualPalmDegreeGraph ρ p m):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    have hqm:actualDegreeAtMost m q.1:=hq.2
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq.1
    exact actualPalmCylinderGeneratorDegreeBound ρ p V m g hqm B hB
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem actualPalmConstructedFiniteDegreeGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (f:GlobalCloudL2)
    (hf:actualDegreeAtMost m f):
    ∃v:GlobalCloudL2,HasDerivWithinAt
      (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t f) v (Ici 0) 0 ∧
      actualDegreeAtMost (m+1) v ∧ ‖v‖≤(26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|))*‖f‖ :=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  obtain ⟨a,ha,he⟩:=actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m f hf
  have hc:=actualPalmDegreeGraphClosedSubset ρ p m ha
  rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S] at hc
  have hd:HasDerivWithinAt (fun t=>S.P t a.1) a.2 (Ici 0) 0:=
    (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous a).mp hc
  refine ⟨a.2,?_,actualPalmDegreeGraphOutputDegree ρ hρ hρ1 p hp hpos m a ha,?_⟩
  · rw [←he];exact hd
  · rw [←he];exact actualPalmDegreeGraphNormBound ρ hρ hρ1 p hp hpos m a ha

#print axioms actualPalmDegreeGraphOutputDegree
#print axioms actualPalmConstructedFiniteDegreeGenerator
end
end ASEPTwoPin
