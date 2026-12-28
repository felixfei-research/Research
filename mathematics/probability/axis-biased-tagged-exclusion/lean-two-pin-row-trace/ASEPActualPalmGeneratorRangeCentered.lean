import ASEPActualPalmConstructedReferenceResolventBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmGraphOutputRange (ρ:ℝ) (p:Fin 4→ℝ):Submodule ℂ GlobalCloudL2:=
  Submodule.map (ContinuousLinearMap.snd ℂ GlobalCloudL2 GlobalCloudL2).toLinearMap (actualPalmCylinderGraph ρ p).topologicalClosure

theorem actualPalmClosedGraphOutputCentered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    a.2 ∅=0:=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|a.2 ∅=0}
  have hclosed:IsClosed K:=isClosed_eq ((actualPalmL2CoeffEval ∅).continuous.comp continuous_snd) continuous_const
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    exact actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 p V g hG
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem actualPalmGraphCenteredOutputDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2):
    f∈(actualPalmGraphOutputRange ρ p).topologicalClosure ↔ f ∅=0:=by
  let R:=actualPalmGraphOutputRange ρ p
  constructor
  · intro hf
    let K:Set GlobalCloudL2:={a|a ∅=0}
    have hK:IsClosed K:=isClosed_eq (actualPalmL2CoeffEval ∅).continuous continuous_const
    have hsub:(↑R:Set GlobalCloudL2)⊆K:=by
      intro g hg
      obtain ⟨a,ha,rfl⟩:=Submodule.mem_map.mp hg
      exact actualPalmClosedGraphOutputCentered ρ hρ hρ1 p hp hpos a ha
    exact closure_minimal hsub hK (by simpa only [←Submodule.topologicalClosure_coe] using hf)
  · intro hf
    haveI:IsClosed (R.topologicalClosure:Set GlobalCloudL2):=Submodule.isClosed_topologicalClosure _
    haveI:CompleteSpace R.topologicalClosure:=IsClosed.completeSpace_coe
    change f∈R.topologicalClosure
    rw [←Submodule.orthogonal_orthogonal R.topologicalClosure,Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    let F:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
    let P:=actualPalmReflectRate p
    let RR:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 P
      (actualPalmReflectRateNonneg p hp) (actualPalmReflectRatePositiveSum p hp hpos)
    have horth:∀u w:GlobalCloudL2,HasDerivWithinAt (fun t=>F.P t u) w (Ici 0) 0→inner ℂ v w=inner ℂ (0:GlobalCloudL2) u:=by
      intro u w hw
      have hq:(u,w)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=by
        rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p F]
        exact (actualPalmIntegralGeneratorGraphDerivative F.P F.contract F.identity F.semigroup F.strongContinuous (u,w)).mpr hw
      have hR:w∈R:=Submodule.mem_map.mpr ⟨(u,w),hq,rfl⟩
      rw [←inner_conj_symm,hv w (R.le_topologicalClosure hR)]
      simp
    have hder:HasDerivWithinAt (fun t=>RR.P t v) 0 (Ici 0) 0:=
      (actualPalmConstructedBothCoreAndAdjoint ρ hρ hρ1 p hp hpos).2.2 v 0 |>.mpr horth
    have hgraph:(v,0)∈(actualPalmCylinderGraph ρ P).topologicalClosure:=by
      rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le P RR]
      exact (actualPalmIntegralGeneratorGraphDerivative RR.P RR.contract RR.identity RR.semigroup RR.strongContinuous (v,0)).mpr hder
    have hzero:∀B:Finset Site,B.Nonempty→v B=0:=actualPalmGraphKernelConstants ρ hρ hρ1 P
      (actualPalmReflectRateNonneg p hp) (actualPalmReflectRatePositiveSum p hp hpos) v hgraph
    rw [lp.inner_eq_tsum]
    rw [show (fun B:Finset Site=>inner ℂ (v B) (f B))=(fun _=>0) from funext (fun B=>by
      by_cases h:B=∅
      · subst B;rw [hf];simp
      · rw [hzero B (Finset.nonempty_iff_ne_empty.mpr h)];simp)]
    simp

#print axioms actualPalmClosedGraphOutputCentered
#print axioms actualPalmGraphCenteredOutputDense
end
end ASEPTwoPin
