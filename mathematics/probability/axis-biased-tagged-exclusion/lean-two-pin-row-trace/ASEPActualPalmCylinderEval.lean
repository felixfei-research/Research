import ASEPActualPalmBernoulliCompleteness
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualCylinderEval (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  ∑B∈V.powerset,g B*(∏x∈B,(actualBulkCentered ρ s (η x):ℂ))

theorem actualCylinderEvalEnlarge (ρ s:ℝ) (V W:Finset Site) (hVW:V⊆W) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    actualCylinderEval ρ s V g η=actualCylinderEval ρ s W g η:=by
  unfold actualCylinderEval
  apply Finset.sum_subset (fun B hB=>Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans hVW))
  intro B _ hB
  rw [hG B (fun h=>hB (Finset.mem_powerset.mpr h)),zero_mul]

theorem actualSpectatorMaskProduct (ρ s:ℝ) (V:Finset Site) (m:({z:Site//z∈V})→Bool) (η:Site→Bool):
    (∏x∈actualSpectatorMaskCloud V m,(actualBulkCentered ρ s (η x):ℂ))=
      (actualBernoulliProductBasis ρ s m (fun x=>η x.val):ℂ):=by
  unfold actualSpectatorMaskCloud actualBernoulliProductBasis
  rw [Finset.prod_map,Finset.prod_filter]
  push_cast
  apply Finset.prod_congr rfl
  intro x _
  cases h:m x <;> simp [h,actualBernoulliFactor]

theorem actualCylinderEvalMask (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V g η=
      ∑m:({z:Site//z∈V})→Bool,g (actualSpectatorMaskCloud V m)*
        (actualBernoulliProductBasis ρ s m (fun x=>η x.val):ℂ):=by
  symm
  unfold actualCylinderEval
  apply Finset.sum_bij (fun m _=>actualSpectatorMaskCloud V m)
  · intro m _;exact Finset.mem_powerset.2 (actualSpectatorMaskCloud_subset V m)
  · intro m _ k _ h;apply (actualSpectatorCloudEquiv V).injective;exact Subtype.ext h
  · intro B hB
    refine ⟨(actualSpectatorCloudEquiv V).symm ⟨B,Finset.mem_powerset.mp hB⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val ((actualSpectatorCloudEquiv V).apply_symm_apply ⟨B,Finset.mem_powerset.mp hB⟩)
  · intro m _
    rw [actualSpectatorMaskProduct ρ s V m η]

def actualCylinderCoefficientOfObservable (ρ s:ℝ) (V:Finset Site)
    (f:(({z:Site//z∈V})→Bool)→ℂ) (B:Finset Site):ℂ:=
  if h:B⊆V then actualBernoulliCoefficient ρ s f ((actualSpectatorCloudEquiv V).symm ⟨B,h⟩) else 0

theorem actualCylinderCoefficientSupport (ρ s:ℝ) (V:Finset Site) (f:(({z:Site//z∈V})→Bool)→ℂ):
    ∀B,¬B⊆V→actualCylinderCoefficientOfObservable ρ s V f B=0:=by
  intro B h
  simp [actualCylinderCoefficientOfObservable,h]

theorem actualCylinderObservableReconstruct (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (f:(({z:Site//z∈V})→Bool)→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V (actualCylinderCoefficientOfObservable ρ s V f) η=f (fun x=>η x.val):=by
  rw [actualCylinderEvalMask]
  have h (m:({z:Site//z∈V})→Bool):
      actualCylinderCoefficientOfObservable ρ s V f (actualSpectatorMaskCloud V m)=actualBernoulliCoefficient ρ s f m:=by
    unfold actualCylinderCoefficientOfObservable
    rw [dif_pos (actualSpectatorMaskCloud_subset V m)]
    exact congrArg (actualBernoulliCoefficient ρ s f) ((actualSpectatorCloudEquiv V).symm_apply_apply m)
  simp_rw [h]
  refine Eq.trans ?_ (actualBernoulliBasisReconstruct ρ s hs hχ f (fun x=>η x.val))
  apply Finset.sum_congr
  · ext m;simp
  · intros;rfl

#print axioms actualCylinderEvalEnlarge
#print axioms actualCylinderEvalMask
#print axioms actualCylinderObservableReconstruct
end
end ASEPTwoPin
