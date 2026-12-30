import ASEP1DAbsoluteMarkedBoundedPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology Relation
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem absoluteMarkedEdgeSwap_uniform (S:Finset ℤ) (p:ℤ→ℝ) (q u v B:ℤ) (hu:|u|≤B) (hv:|v|≤B)
    (H:generatingAvoidEdge S p q u v):
    ∀η:ℤ→Bool,η q=true→AbsoluteMarkedBounded S p B 1 (q,η) (q,η ∘ Equiv.swap u v):=by
  intro η hη
  by_cases h:η u=η v
  · have he:η ∘ Equiv.swap u v=η:=by
      ext z
      by_cases hu:z=u
      · subst z;simp [h]
      by_cases hv:z=v
      · subst z;simp [h]
      simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hu hv]
    rw [he];exact absoluteMarkedBounded_refl ..
  · cases hu':η u <;> cases hv':η v
    · simp [hu',hv'] at h
    · apply absoluteMarkedBounded_single
      exact ⟨v,u,hv,hu,generatingEdge_symm S p H.2.2,hv',hu',hη,by simp [H.2.1.symm],by rw [Equiv.swap_comm]⟩
    · apply absoluteMarkedBounded_single
      exact ⟨u,v,hu,hv,H.2.2,hu',hv',hη,by simp [H.1.symm],rfl⟩
    · simp [hu',hv'] at h
theorem absoluteMarkedPathSwap_uniformAvoid (S:Finset ℤ) (p:ℤ→ℝ) (q u v:ℤ)
    (H:ReflTransGen (generatingAvoidEdge S p q) u v):
    ∃B:ℤ,∃N:ℕ,0≤B∧∀η:ℤ→Bool,η q=true→AbsoluteMarkedBounded S p B N (q,η) (q,η ∘ Equiv.swap u v):=by
  induction H using Relation.ReflTransGen.head_induction_on with
  | refl=>exact ⟨0,0,le_rfl,fun η hη=>by simpa using absoluteMarkedBounded_refl S p 0 0 (q,η)⟩
  | @head x z h H ih=>
    obtain ⟨B,N,hB,hN⟩:=ih
    let C:=max |x| |z|
    have hC:0≤C:=(abs_nonneg x).trans (le_max_left _ _)
    refine ⟨max B C,N+2,(le_max_left _ _).trans' hB,?_⟩
    intro η hη
    by_cases hv:v=x
    · subst v;simpa using absoluteMarkedBounded_refl S p (max B C) (N+2) (q,η)
    by_cases hz:v=z
    · subst v
      exact absoluteMarkedBounded_widen S p (le_max_right _ _) (by omega) (absoluteMarkedEdgeSwap_uniform S p q x z C (le_max_left _ _) (le_max_right _ _) h η hη)
    have h1:=absoluteMarkedEdgeSwap_uniform S p q x z C (le_max_left _ _) (le_max_right _ _) h η hη
    have hη1:(η ∘ Equiv.swap x z) q=true:=by simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h.1.symm h.2.1.symm,hη]
    have h2:=hN _ hη1
    have hV:v≠q:=by
      rcases H.cases_tail with e|⟨w,hw,hWV⟩
      · exact e ▸ h.2.1
      · exact hWV.2.1
    have hη2:((η ∘ Equiv.swap x z) ∘ Equiv.swap z v) q=true:=by simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h.2.1.symm hV.symm,Equiv.swap_apply_of_ne_of_ne h.1.symm h.2.1.symm,hη]
    have h3:=absoluteMarkedEdgeSwap_uniform S p q x z C (le_max_left _ _) (le_max_right _ _) h _ hη2
    have hperm:((η ∘ Equiv.swap x z) ∘ Equiv.swap z v) ∘ Equiv.swap x z=η ∘ Equiv.swap x v:=by
      ext j
      simp only [Function.comp_apply]
      congr 1
      have J:=Equiv.swap_mul_swap_mul_swap (x:=v) (y:=z) (z:=x) hz hv
      rw [Equiv.swap_comm z x,Equiv.swap_comm v z] at J
      exact congrArg (fun e:Equiv.Perm ℤ=>e j) J
    rw [hperm] at h3
    have h4:=absoluteMarkedBounded_append S p (absoluteMarkedBounded_append S p h1 h2) h3
    exact absoluteMarkedBounded_widen S p (by omega) (by omega) h4
theorem absoluteMarkedUnmarkedSwap_uniform (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (q u v:ℤ) (hu:u≠q) (hv:v≠q):
    ∃B:ℤ,∃N:ℕ,0≤B∧∀η:ℤ→Bool,η q=true→AbsoluteMarkedBounded S p B N (q,η) (q,η ∘ Equiv.swap u v):=
  absoluteMarkedPathSwap_uniformAvoid S p q u v (generatingAvoid_connected S p hgen hdiv q u v hu hv)
#print axioms absoluteMarkedEdgeSwap_uniform
#print axioms absoluteMarkedPathSwap_uniformAvoid
#print axioms absoluteMarkedUnmarkedSwap_uniform
end
end ASEP1D
