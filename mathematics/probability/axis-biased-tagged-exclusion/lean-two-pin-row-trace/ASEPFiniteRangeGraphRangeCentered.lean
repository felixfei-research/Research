import ASEPFiniteRangeGraphKernelConstants
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeGraphOutputRange (ρ:ℝ) (D:Finset Site) (p:Site→ℝ):Submodule ℂ GlobalCloudL2:=
  Submodule.map (ContinuousLinearMap.snd ℂ GlobalCloudL2 GlobalCloudL2).toLinearMap (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure

theorem asepFiniteRangeClosedGraphOutputCentered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    a.2 ∅=0:=by
  let K:Set (GlobalCloudL2×GlobalCloudL2):={a|a.2 ∅=0}
  have hclosed:IsClosed K:=isClosed_eq ((actualPalmL2CoeffEval ∅).continuous.comp continuous_snd) continuous_const
  have hsub:(↑(asepFiniteRangeCylinderGraph ρ D p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos q hq
    exact asepFiniteRangeGeneratorEmptyZero ρ D hD p V g hG
  exact closure_minimal hsub hclosed (by simpa only [←Submodule.topologicalClosure_coe] using ha)

theorem asepFiniteRangeGraphCenteredOutputDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:GlobalCloudL2):
    f∈(asepFiniteRangeGraphOutputRange ρ D p).topologicalClosure ↔ f ∅=0:=by
  let R:=asepFiniteRangeGraphOutputRange ρ D p
  constructor
  · intro hf
    let K:Set GlobalCloudL2:={a|a ∅=0}
    have hK:IsClosed K:=isClosed_eq (actualPalmL2CoeffEval ∅).continuous continuous_const
    have hsub:(↑R:Set GlobalCloudL2)⊆K:=by
      intro g hg
      obtain ⟨a,ha,rfl⟩:=Submodule.mem_map.mp hg
      exact asepFiniteRangeClosedGraphOutputCentered ρ hρ hρ1 D hD p hp hpos a ha
    exact closure_minimal hsub hK (by simpa only [←Submodule.topologicalClosure_coe] using hf)
  · intro hf
    haveI:IsClosed (R.topologicalClosure:Set GlobalCloudL2):=Submodule.isClosed_topologicalClosure _
    haveI:CompleteSpace R.topologicalClosure:=IsClosed.completeSpace_coe
    change f∈R.topologicalClosure
    rw [←Submodule.orthogonal_orthogonal R.topologicalClosure,Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hgraph:(v,(0:GlobalCloudL2))∈asepFiniteRangeClosedGeneratorGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z)):=by
      apply (asepFiniteRangeActualAdjointGraphEquality ρ hρ hρ1 D hD p hp hpos _).mpr
      intro b hb
      have hR:b.2∈R:=Submodule.mem_map.mpr ⟨b,hb,rfl⟩
      rw [←inner_conj_symm,hv b.2 (R.le_topologicalClosure hR)]
      simp
    have hD':∀z∈D.image (fun z=>-z),z≠0:=by
      intro z hz
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
      simpa using hD w hw
    have hpos':0<∑i∈D.image (fun z=>-z),p (-i):=by
      rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)]
      simpa using hpos
    have hzero:∀B:Finset Site,B.Nonempty→v B=0:=asepFiniteRangeGraphKernelConstants ρ hρ hρ1 _ hD' _ (fun z=>hp _) hpos' v hgraph
    rw [lp.inner_eq_tsum]
    rw [show (fun B:Finset Site=>inner ℂ (v B) (f B))=(fun _=>0) from funext (fun B=>by
      by_cases h:B=∅
      · subst B;rw [hf];simp
      · rw [hzero B (Finset.nonempty_iff_ne_empty.mpr h)];simp)]
    simp

#print axioms asepFiniteRangeClosedGraphOutputCentered
#print axioms asepFiniteRangeGraphCenteredOutputDense
end
end ASEPTwoPin
