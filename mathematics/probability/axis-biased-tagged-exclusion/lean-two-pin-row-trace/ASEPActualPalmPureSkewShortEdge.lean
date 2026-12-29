import ASEPActualPalmHorizontalSkewDecomposition
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPureSkewShortEdge (ρ:ℝ) (g:Finset Site→ℂ) (B:Finset Site) (a b:Site):ℂ:=
  if |a.1-b.1|≤2 ∧ |a.2-b.2|≤2 then actualPureSkewConnector ρ a b g B else 0

theorem actualPureSkewShortEdgeReverse (ρ:ℝ) (g:Finset Site→ℂ) (B:Finset Site) (a b:Site):
    actualPureSkewShortEdge ρ g B b a= -actualPureSkewShortEdge ρ g B a b:=by
  unfold actualPureSkewShortEdge
  rw [abs_sub_comm b.1 a.1,abs_sub_comm b.2 a.2]
  split_ifs
  · exact actualPureSkewConnectorReverse ρ a b g B
  · simp

def actualPureSkewShortSupport (V B:Finset Site):Finset Site:=
  (V∪B).biUnion (fun a=> (Finset.Icc (a.1-2) (a.1+2)).product (Finset.Icc (a.2-2) (a.2+2)))

theorem actualPureSkewShortSupportMem (V B:Finset Site) (a b:Site) (hb:b∈V∪B)
    (hx:|a.1-b.1|≤2) (hy:|a.2-b.2|≤2):a∈actualPureSkewShortSupport V B:=by
  unfold actualPureSkewShortSupport
  apply Finset.mem_biUnion.mpr
  refine ⟨b,hb,?_⟩
  apply Finset.mem_product.mpr
  constructor <;> apply Finset.mem_Icc.mpr
  · rw [abs_le] at hx;omega
  · rw [abs_le] at hy;omega

theorem actualPureSkewShortEdgeOutside (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (B:Finset Site) (a:Site) (ha:a∉actualPureSkewShortSupport V B) (b:Site):
    actualPureSkewShortEdge ρ g B a b=0:=by
  unfold actualPureSkewShortEdge
  split_ifs with h
  · have ha':a∉V∪B:=fun hh=>ha (actualPureSkewShortSupportMem V B a a hh (by simp) (by simp))
    have hb':b∉V∪B:=fun hh=>ha (actualPureSkewShortSupportMem V B a b hh h.1 h.2)
    exact actualPureSkewConnectorOutside ρ V g hG B a b ha' hb'
  · rfl

theorem actualPureSkewShortEdgeNorth (ρ:ℝ) (g:Finset Site→ℂ) (B:Finset Site) (a:Site):
    actualDegreeOneSqueezedEdge (actualPureSkewShortEdge ρ g B) (0,1) a=
    actualDegreeOneSqueezedEdge (fun a b=>actualPureSkewConnector ρ a b g B) (0,1) a:=by
  rcases a with ⟨x,y⟩
  rw [actualDegreeOneSqueezedNorth,actualDegreeOneSqueezedNorth]
  unfold actualPureSkewShortEdge
  split_ifs <;> simp_all <;> omega

#print axioms actualPureSkewShortEdgeOutside
#print axioms actualPureSkewShortEdgeNorth
end
end ASEPTwoPin
