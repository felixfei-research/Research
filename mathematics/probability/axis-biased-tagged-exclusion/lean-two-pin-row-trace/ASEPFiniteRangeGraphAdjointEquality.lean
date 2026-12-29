import ASEPFiniteRangeGraphAdjointPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
theorem asepFiniteRangeAdjointGraphEquality (ρ:ℝ) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (lam:ℝ) (hlam:0<lam)
    (hR:∀f:GlobalCloudL2,∃z∈(asepFiniteRangeCylinderGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z))).topologicalClosure,actualPalmGraphResolventMap lam z=f)
    (hF:∀f:GlobalCloudL2,∃z∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure,actualPalmGraphResolventMap lam z=f)
    (a:GlobalCloudL2×GlobalCloudL2):
    a∈(asepFiniteRangeCylinderGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z))).topologicalClosure↔
      ∀b∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure,inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  constructor
  · intro ha b hb
    exact asepFiniteRangeClosedCylinderGraphAdjointPair ρ D hD p a b ha hb
  · intro ha
    obtain ⟨w,hw,he⟩:=hR (actualPalmGraphResolventMap lam a)
    have hsub:actualPalmGraphResolventMap lam (a-w)=0:=by rw [map_sub,he,sub_self]
    have hadd:∀b∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure,
      inner ℂ (a-w).1 b.2=inner ℂ (a-w).2 b.1:=by
      intro b hb
      change inner ℂ (a.1-w.1) b.2=inner ℂ (a.2-w.2) b.1
      rw [inner_sub_left,inner_sub_left,ha b hb,asepFiniteRangeClosedCylinderGraphAdjointPair ρ D hD p w b hw hb]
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

theorem asepFiniteRangeActualAdjointGraphEquality (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2):
    a∈asepFiniteRangeClosedGeneratorGraph ρ (D.image (fun z=>-z)) (fun z=>p (-z))↔
      ∀b∈asepFiniteRangeClosedGeneratorGraph ρ D p,inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  have hD':∀z∈D.image (fun z=>-z),z≠0:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    simpa using hD w hw
  have hpos':0<∑i∈D.image (fun z=>-z),p (-i):=by
    rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)]
    simpa using hpos
  exact asepFiniteRangeAdjointGraphEquality ρ D hD p 1 (by norm_num)
    (asepFiniteRangeActualResolventOnto ρ hρ hρ1 _ hD' _ (fun z=>hp _) hpos' 1 (by norm_num))
    (asepFiniteRangeActualResolventOnto ρ hρ hρ1 D hD p hp hpos 1 (by norm_num)) a

#print axioms asepFiniteRangeActualAdjointGraphEquality
#print axioms asepFiniteRangeAdjointGraphEquality
end
end ASEPTwoPin
