import ASEP1DMarkedGeneratingAvoid
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
abbrev AbsoluteMarkedState:=ℤ×(ℤ→Bool)
def absoluteMarkedLegalStep (S:Finset ℤ) (p:ℤ→ℝ) (s t:AbsoluteMarkedState):Prop:=
  ∃u v:ℤ,generatingEdge S p u v∧s.2 u=true∧s.2 v=false∧s.2 s.1=true∧
    t.1=(if s.1=u then v else s.1)∧t.2=s.2 ∘ Equiv.swap u v
theorem absoluteMarkedLegalStep_occupied (S:Finset ℤ) (p:ℤ→ℝ) {s t:AbsoluteMarkedState}
    (H:absoluteMarkedLegalStep S p s t):t.2 t.1=true:=by
  obtain ⟨u,v,hu,hU,hV,hS,ht,hη⟩:=H
  rw [hη,ht]
  by_cases h:s.1=u
  · simp [h,hu.1,hU]
  · have hn:s.1≠v:=by intro E;rw [E,hV] at hS;contradiction
    simp [h,Equiv.swap_apply_of_ne_of_ne h hn,hS]
theorem absoluteMarkedEdgeSwap_avoid (S:Finset ℤ) (p:ℤ→ℝ) (q u v:ℤ) (η:ℤ→Bool) (hη:η q=true)
    (H:generatingAvoidEdge S p q u v):
    ReflTransGen (absoluteMarkedLegalStep S p) (q,η) (q,η ∘ Equiv.swap u v):=by
  have hn:=H.2.2.1
  by_cases h:η u=η v
  · have he:η ∘ Equiv.swap u v=η:=by
      ext z
      by_cases hu:z=u
      · subst z;simp [h]
      by_cases hv:z=v
      · subst z;simp [h]
      simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hu hv]
    rw [he]
  · cases hu:η u <;> cases hv:η v
    · simp [hu,hv] at h
    · apply ReflTransGen.single
      exact ⟨v,u,generatingEdge_symm S p H.2.2,hv,hu,hη,by simp [H.2.1.symm],by rw [Equiv.swap_comm]⟩
    · apply ReflTransGen.single
      exact ⟨u,v,H.2.2,hu,hv,hη,by simp [H.1.symm],rfl⟩
    · simp [hu,hv] at h
theorem absoluteMarkedTagEdge (S:Finset ℤ) (p:ℤ→ℝ) (u v:ℤ) (η:ℤ→Bool)
    (hu:η u=true) (hv:η v=false) (hEdge:generatingEdge S p u v):
    absoluteMarkedLegalStep S p (u,η) (v,η ∘ Equiv.swap u v):=
  ⟨u,v,hEdge,hu,hv,hu,by simp,rfl⟩
#print axioms absoluteMarkedLegalStep_occupied
#print axioms absoluteMarkedEdgeSwap_avoid
#print axioms absoluteMarkedTagEdge
end
end ASEP1D
