import ASEP1DAbsoluteMarkedSwap
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem absoluteMarkedPathSwap_avoid (S:Finset ℤ) (p:ℤ→ℝ) (q u v:ℤ)
    (H:ReflTransGen (generatingAvoidEdge S p q) u v):
    ∀η:ℤ→Bool,η q=true→ReflTransGen (absoluteMarkedLegalStep S p) (q,η) (q,η ∘ Equiv.swap u v):=by
  induction H using Relation.ReflTransGen.head_induction_on with
  | refl=>intro η hη;simpa using (ReflTransGen.refl (r:=absoluteMarkedLegalStep S p) (a:=(q,η)))
  | @head x z h H ih=>
    intro η hη
    by_cases hv:v=x
    · subst v;simpa using (ReflTransGen.refl (r:=absoluteMarkedLegalStep S p) (a:=(q,η)))
    by_cases hz:v=z
    · subst v;exact absoluteMarkedEdgeSwap_avoid S p q x z η hη h
    have h1:=absoluteMarkedEdgeSwap_avoid S p q x z η hη h
    have hη1:(η ∘ Equiv.swap x z) q=true:=by simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h.1.symm h.2.1.symm,hη]
    have h2:=ih _ hη1
    have hV:v≠q:=by
      rcases H.cases_tail with e|⟨w,hw,hWV⟩
      · exact e ▸ h.2.1
      · exact hWV.2.1
    have hη2:((η ∘ Equiv.swap x z) ∘ Equiv.swap z v) q=true:=by simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h.2.1.symm hV.symm,Equiv.swap_apply_of_ne_of_ne h.1.symm h.2.1.symm,hη]
    have h3:=absoluteMarkedEdgeSwap_avoid S p q x z _ hη2 h
    have hperm:((η ∘ Equiv.swap x z) ∘ Equiv.swap z v) ∘ Equiv.swap x z=η ∘ Equiv.swap x v:=by
      ext j
      simp only [Function.comp_apply]
      congr 1
      have J:=Equiv.swap_mul_swap_mul_swap (x:=v) (y:=z) (z:=x) hz hv
      rw [Equiv.swap_comm z x,Equiv.swap_comm v z] at J
      exact congrArg (fun e:Equiv.Perm ℤ=>e j) J
    rw [hperm] at h3
    exact (h1.trans h2).trans h3
theorem absoluteMarkedUnmarkedSwap (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (q u v:ℤ) (hu:u≠q) (hv:v≠q) (η:ℤ→Bool) (hη:η q=true):
    ReflTransGen (absoluteMarkedLegalStep S p) (q,η) (q,η ∘ Equiv.swap u v):=
  absoluteMarkedPathSwap_avoid S p q u v (generatingAvoid_connected S p hgen hdiv q u v hu hv) η hη
#print axioms absoluteMarkedPathSwap_avoid
#print axioms absoluteMarkedUnmarkedSwap
end
end ASEP1D
