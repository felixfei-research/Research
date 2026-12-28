import ASEPActualPalmCoefficientAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2500000

theorem actualBernoulliCoefficientExpansionInverse {ι:Type*} [Fintype ι] (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (c:(ι→Bool)→ℂ) (k:ι→Bool):
    actualBernoulliCoefficient ρ s (fun a=>∑m:ι→Bool,c m*(actualBernoulliProductBasis ρ s m a:ℂ)) k=c k:=by
  unfold actualBernoulliCoefficient
  calc
    _=∑m:ι→Bool,c m*(∑a:ι→Bool,(actualBernoulliProductWeight ρ a:ℂ)*(actualBernoulliProductBasis ρ s m a:ℂ)*
        (actualBernoulliProductBasis ρ s k a:ℂ)):=by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro m _
      apply Finset.sum_congr rfl;intro a _;ring
    _=∑m:ι→Bool,c m*(if m=k then 1 else 0):=by
      apply Finset.sum_congr rfl;intro m _
      congr 1
      have h:=actualBernoulliProductBasis_orthonormal ρ s hs hχ m k
      by_cases hm:m=k
      · rw [if_pos hm] at h ⊢
        exact_mod_cast h
      · rw [if_neg hm] at h ⊢
        exact_mod_cast h
    _=_:=by simp

theorem actualCylinderCoeffEvalInverse (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    actualCylinderCoefficientOfObservable ρ s V (fun m=>actualCylinderEval ρ s V g (actualCylinderMaskExtend V m)) B=g B:=by
  unfold actualCylinderCoefficientOfObservable
  split_ifs with h
  · let k:({z:Site//z∈V})→Bool:=(actualSpectatorCloudEquiv V).symm ⟨B,h⟩
    have hm (m:({z:Site//z∈V})→Bool):
        actualCylinderEval ρ s V g (actualCylinderMaskExtend V m)=
          ∑j:({z:Site//z∈V})→Bool,g (actualSpectatorMaskCloud V j)*(actualBernoulliProductBasis ρ s j m:ℂ):=by
      rw [actualCylinderEvalMask]
      have he:(fun x:{z:Site//z∈V}=>actualCylinderMaskExtend V m x.val)=m:=by
        funext x;simp [actualCylinderMaskExtend,x.property]
      rw [he]
    simp_rw [hm]
    have hcoe:actualBernoulliCoefficient ρ s
      (fun m:({z:Site//z∈V})→Bool=>∑j:({z:Site//z∈V})→Bool,g (actualSpectatorMaskCloud V j)*(actualBernoulliProductBasis ρ s j m:ℂ)) k=
      g (actualSpectatorMaskCloud V k):=by
      convert @actualBernoulliCoefficientExpansionInverse {z:Site//z∈V} (Finset.Subtype.fintype V) ρ s hs hχ (fun j=>g (actualSpectatorMaskCloud V j)) k using 1
      congr 1
      funext a
      apply Finset.sum_congr
      · ext j;simp
      · intros;rfl
    change actualBernoulliCoefficient ρ s (fun m:({z:Site//z∈V})→Bool=>∑j:({z:Site//z∈V})→Bool,g (actualSpectatorMaskCloud V j)*(actualBernoulliProductBasis ρ s j m:ℂ)) k=g B
    rw [hcoe]
    exact congrArg g (congrArg Subtype.val ((actualSpectatorCloudEquiv V).apply_symm_apply ⟨B,h⟩))
  · exact (hG B h).symm

theorem actualCylinderEvalInjective (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆V→v B=0)
    (h:∀η:Site→Bool,actualCylinderEval ρ s V u η=actualCylinderEval ρ s V v η):u=v:=by
  funext B
  rw [←actualCylinderCoeffEvalInverse ρ s hs hχ V u hU B,←actualCylinderCoeffEvalInverse ρ s hs hχ V v hV B]
  simp_rw [h]

#print axioms actualBernoulliCoefficientExpansionInverse
#print axioms actualCylinderCoeffEvalInverse
#print axioms actualCylinderEvalInjective
end
end ASEPTwoPin
