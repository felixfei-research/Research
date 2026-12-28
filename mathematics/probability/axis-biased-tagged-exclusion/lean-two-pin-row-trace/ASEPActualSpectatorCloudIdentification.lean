import ASEPActualBulkSpectatorSymmetric
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualSpectatorMaskCloud (S:Finset Site) (m:({z:Site//z∈S})→Bool):Finset Site:=
  (Finset.univ.filter fun z=>m z=true).map ⟨Subtype.val,Subtype.val_injective⟩

theorem actualSpectatorMaskCloud_mem (S:Finset Site) (m:({z:Site//z∈S})→Bool) (z:Site):
    z∈actualSpectatorMaskCloud S m↔∃ hz:z∈S,m ⟨z,hz⟩=true:=by
  unfold actualSpectatorMaskCloud
  simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨v,hv⟩,hm,rfl⟩;exact ⟨hv,hm⟩
  · rintro ⟨hz,hm⟩;exact ⟨⟨z,hz⟩,hm,rfl⟩

theorem actualSpectatorMaskCloud_subset (S:Finset Site) (m:({z:Site//z∈S})→Bool):
    actualSpectatorMaskCloud S m⊆S:=by
  intro z hz
  exact ((actualSpectatorMaskCloud_mem S m z).1 hz).choose

def actualSpectatorCloudEquiv (S:Finset Site):
    (({z:Site//z∈S})→Bool)≃{B:Finset Site//B⊆S}:=
  ⟨fun m=>⟨actualSpectatorMaskCloud S m,actualSpectatorMaskCloud_subset S m⟩,
    fun B z=>decide (z.val∈B.val),by
      intro m;funext z
      have hm: z.val∈actualSpectatorMaskCloud S m↔m z=true:=by
        rw [actualSpectatorMaskCloud_mem]
        exact ⟨fun h=>h.choose_spec,fun h=>⟨z.property,h⟩⟩
      change decide (z.val∈actualSpectatorMaskCloud S m)=m z
      cases h:m z
      · apply decide_eq_false;exact fun hz=>by have:=hm.1 hz;simp [h] at this
      · apply decide_eq_true;exact hm.2 h,
    by
      intro B;apply Subtype.ext;ext z
      rw [actualSpectatorMaskCloud_mem]
      constructor
      · rintro ⟨hz,hm⟩;exact of_decide_eq_true hm
      · intro hz;exact ⟨B.property hz,decide_eq_true hz⟩⟩

def actualLocalCloud (a b:Site) (S:Finset Site) (i:Fin 4):Finset Site:=
  if i=0 then S else if i=1 then insert a S else if i=2 then insert b S else insert a (insert b S)

def actualSiteSpectatorCoefficients (S:Finset Site) (a b:Site) (g:Finset Site→ℂ)
    (m:({z:Site//z∈S})→Bool) (i:Fin 4):ℂ:=g (actualLocalCloud a b (actualSpectatorMaskCloud S m) i)

theorem actualBulkSpectatorSiteFormExact (S:Finset Site) (a b:Site) (g:Finset Site→ℂ)
    (ρ s p q:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)):
    actualBulkSpectatorForm ρ s p q (actualSiteSpectatorCoefficients S a b g)=
      (p+q)/4*(∑ B∈S.powerset,2*‖g (insert a B)-g (insert b B)‖^2):=by
  rw [actualBulkSpectatorFormExact ρ s p q hs hχ]
  apply congrArg (fun z:ℝ=>(p+q)/4*z)
  have he: (∑ m:({z:Site//z∈S})→Bool,2*‖g (insert a (actualSpectatorMaskCloud S m))-g (insert b (actualSpectatorMaskCloud S m))‖^2)=
      ∑ B∈S.powerset,2*‖g (insert a B)-g (insert b B)‖^2:=by
    apply Finset.sum_bij (fun m _=>actualSpectatorMaskCloud S m)
    · intro m _;exact Finset.mem_powerset.2 (actualSpectatorMaskCloud_subset S m)
    · intro m _ k _ h
      apply (actualSpectatorCloudEquiv S).injective
      exact Subtype.ext h
    · intro B hB
      refine ⟨(actualSpectatorCloudEquiv S).symm ⟨B,Finset.mem_powerset.mp hB⟩,Finset.mem_univ _,?_⟩
      exact congrArg Subtype.val ((actualSpectatorCloudEquiv S).apply_symm_apply ⟨B,Finset.mem_powerset.mp hB⟩)
    · intros;rfl
  simp only [actualSiteSpectatorCoefficients,actualLocalCloud]
  norm_num
  convert he using 2
  ext m;simp

#print axioms actualSpectatorCloudEquiv
#print axioms actualBulkSpectatorSiteFormExact
end
end ASEPTwoPin
