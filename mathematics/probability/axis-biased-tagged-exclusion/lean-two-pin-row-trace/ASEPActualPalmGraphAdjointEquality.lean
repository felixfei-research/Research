import ASEPActualPalmGraphAdjointPair
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmClosedGraphDenseResolventOnto (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ) (hlam:0<lam)
    (G:Submodule ℂ (GlobalCloudL2×GlobalCloudL2)) (hG:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)))
    (hsub:actualPalmCylinderGraph ρ p≤G) (hd:∀z∈G,(inner ℂ z.1 z.2).re≤0)
    (hrange:(actualPalmCylinderResolventRange ρ p lam).topologicalClosure=⊤):
    ∀f:GlobalCloudL2,∃z∈G,actualPalmGraphResolventMap lam z=f:=by
  haveI:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)):=hG
  haveI:CompleteSpace G:=IsClosed.completeSpace_coe
  let T:=fun z:G=>actualPalmGraphResolventMap lam z.1
  have hT:=actualPalmClosedDissipativeGraphResolventAntilipschitz lam hlam G hd
  have hclosed:IsClosed (Set.range T):=hT.isClosed_range ((actualPalmGraphResolventMap lam).uniformContinuous.comp uniformContinuous_subtype_val)
  have hcontain:(actualPalmCylinderResolventRange ρ p lam:Set GlobalCloudL2)⊆Set.range T:=by
    intro z hz
    rw [←actualPalmCylinderGraphResolventImage] at hz
    obtain ⟨a,ha,he⟩:=Submodule.mem_map.mp hz
    exact ⟨⟨a,hsub ha⟩,he⟩
  intro f
  have hf:f∈Set.range T:=by
    apply closure_minimal hcontain hclosed
    change f∈((actualPalmCylinderResolventRange ρ p lam).topologicalClosure:Set GlobalCloudL2)
    rw [hrange]
    simp
  obtain ⟨z,hz⟩:=hf
  exact ⟨z.1,z.2,hz⟩

theorem actualPalmAdjointGraphEquality (ρ:ℝ) (p:Fin 4→ℝ) (lam:ℝ) (hlam:0<lam)
    (hR:∀f:GlobalCloudL2,∃z∈(actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure,actualPalmGraphResolventMap lam z=f)
    (hF:∀f:GlobalCloudL2,∃z∈(actualPalmCylinderGraph ρ p).topologicalClosure,actualPalmGraphResolventMap lam z=f)
    (a:GlobalCloudL2×GlobalCloudL2):
    a∈(actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure↔
      ∀b∈(actualPalmCylinderGraph ρ p).topologicalClosure,inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  constructor
  · intro ha b hb
    exact actualPalmClosedCylinderGraphAdjointPair ρ p a b ha hb
  · intro ha
    obtain ⟨w,hw,he⟩:=hR (actualPalmGraphResolventMap lam a)
    have hsub:actualPalmGraphResolventMap lam (a-w)=0:=by rw [map_sub,he,sub_self]
    have hadd:∀b∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      inner ℂ (a-w).1 b.2=inner ℂ (a-w).2 b.1:=by
      intro b hb
      change inner ℂ (a.1-w.1) b.2=inner ℂ (a.2-w.2) b.1
      rw [inner_sub_left,inner_sub_left,ha b hb,actualPalmClosedCylinderGraphAdjointPair ρ p w b hw hb]
    let z:=a-w
    have hrel:(lam:ℂ) • z.1=z.2:=by
      change actualPalmGraphResolventMap lam z=0 at hsub
      rw [actualPalmGraphResolventMap_apply,sub_eq_zero] at hsub
      exact hsub
    have hzero:∀f:GlobalCloudL2,inner ℂ z.1 f=0:=by
      intro f
      obtain ⟨b,hb,he⟩:=hF f
      rw [←he,actualPalmGraphResolventMap_apply,inner_sub_right,inner_smul_right]
      rw [hadd b hb,←hrel,inner_smul_left]
      simp
    have h1:z.1=0:=by
      have hz:=hzero z.1
      rw [inner_self_eq_zero] at hz
      exact hz
    have h2:z.2=0:=by rw [←hrel,h1,smul_zero]
    have hz:z=0:=Prod.ext h1 h2
    have hEq:a=w:=sub_eq_zero.mp hz
    rwa [hEq]

#print axioms actualPalmClosedGraphDenseResolventOnto
#print axioms actualPalmAdjointGraphEquality
end
end ASEPTwoPin
