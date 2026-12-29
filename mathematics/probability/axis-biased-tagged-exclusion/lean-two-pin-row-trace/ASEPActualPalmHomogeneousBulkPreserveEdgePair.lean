import ASEPActualPalmVerticalTranslationSkewDiscrepancy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCylinderInnerFiniteClouds (S:Finset (Finset Site)) (u g:Finset Site→ℂ) (hU:∀B∉S,u B=0):
    actualCylinderCoefficientInner u g=∑B∈S,star (u B)*g B:=by
  unfold actualCylinderCoefficientInner
  exact tsum_eq_sum (fun B hB=>by rw [hU B hB,star_zero,zero_mul])

theorem actualPurePreserveEdgePair (ρ:ℝ) (a b:Site) (n:ℕ) (f g:Finset Site→ℂ)
    (S:Finset (Finset Site)) (hf:∀B∉S,f B=0) (hg:∀B∉S,g B=0)
    (hc:∀B∈S,B.card=n) (hF:∀B,B.card≠n→f B=0):
    actualCylinderCoefficientInner g (actualPureSkewConnector ρ a b f)=
      -(2*(ρ:ℂ)-1)*latticeEdgeSkew f g S a b:=by
  let U:=S∪S.image (swapSet a b)
  have hsub:S⊆U:=fun B hB=>Finset.mem_union_left _ hB
  have hU:∀B∈U,swapSet a b B∈U:=by
    intro B hB;rcases Finset.mem_union.mp hB with h|h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B,h,rfl⟩)
    · obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp h
      rw [swapSet_inv];exact Finset.mem_union_left _ hC
  have hUc:∀B∈U,B.card=n:=by
    intro B hB;rcases Finset.mem_union.mp hB with h|h
    · exact hc B h
    · obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp h
      rw [swapSet_card,hc C hC]
  have hUf:∀B∉U,f B=0:=fun B hB=>hf B (fun h=>hB (hsub h))
  have hUg:∀B∉U,g B=0:=fun B hB=>hg B (fun h=>hB (hsub h))
  rw [actualCylinderInnerFiniteClouds U _ _ hUg]
  have hS:latticeEdgeSkew f g S a b=latticeEdgeSkew f g U a b:=by
    unfold latticeEdgeSkew
    apply Finset.sum_subset hsub
    intro B hBU hBS
    exact latticeSkew_outside f g S hf hg a b B hBS
  rw [hS]
  let F:=fun B:Finset Site=>if a∈B ∧ b∉B then star (g B)*f (swapSet a b B) else 0
  let G:=fun B:Finset Site=>if b∈B ∧ a∉B then star (g B)*f (swapSet a b B) else 0
  let H:=fun B:Finset Site=>if a∈B ∧ b∉B then star (g (swapSet a b B))*f B else 0
  have hReindex:∑B∈U,G B=∑B∈U,H B:=by
    apply Finset.sum_bij' (fun B _=>swapSet a b B) (fun B _=>swapSet a b B)
    · exact hU
    · exact hU
    · exact fun B _=>swapSet_inv _ _ B
    · exact fun B _=>swapSet_inv _ _ B
    · intro B hB
      unfold G H
      rw [swapSet_inv]
      simp [swapSet_mem,Equiv.swap_apply_left,Equiv.swap_apply_right,and_comm]
  have hTerm:∀B∈U,star (g B)*actualPureSkewConnector ρ a b f B=(2*(ρ:ℂ)-1)*(G B-F B):=by
    intro B hB
    rw [actualPureSkewConnectorHomogeneousPreserve ρ a b n f hF B (hUc B hB)]
    unfold G F actualCloudPermutation
    rw [Equiv.symm_swap]
    change star (g B)*((2*(ρ:ℂ)-1)*((if b∈B then f (swapSet a b B) else 0)-(if a∈B then f (swapSet a b B) else 0)))=_
    by_cases ha:a∈B <;> by_cases hb:b∈B <;> simp [ha,hb] <;> ring
  rw [Finset.sum_congr rfl hTerm,←Finset.mul_sum,Finset.sum_sub_distrib,hReindex]
  unfold latticeEdgeSkew latticeSkewTerm
  have hL:∑B∈U,(if a∈B ∧ b∉B then star (g B)*f (swapSet a b B)-star (g (swapSet a b B))*f B else 0)=
    ∑B∈U,(F B-H B):=by
    apply Finset.sum_congr rfl;intro B _
    unfold F H
    split_ifs <;> simp
  rw [hL,Finset.sum_sub_distrib]
  ring

#print axioms actualPurePreserveEdgePair
end
end ASEPTwoPin
