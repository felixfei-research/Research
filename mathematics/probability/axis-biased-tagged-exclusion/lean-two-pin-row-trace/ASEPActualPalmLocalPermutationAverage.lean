import ASEPActualPalmGlobalPermutationL2
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualLocalPermutationLp (S:Finset Site) (e:Equiv.Perm {a // a∈S}) (g:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPermutationLp (Equiv.Perm.ofSubtype e) g

def actualLocalPermutationAverage (S:Finset Site) (g:GlobalCloudL2):GlobalCloudL2:=
    ((Fintype.card (Equiv.Perm {a // a∈S}):ℂ)⁻¹) •
      ∑e:Equiv.Perm {a // a∈S},actualLocalPermutationLp S e g

theorem actualLocalPermutationAverageInvariant (S:Finset Site) (d:Equiv.Perm {a // a∈S}) (g:GlobalCloudL2):
    actualLocalPermutationLp S d (actualLocalPermutationAverage S g)=actualLocalPermutationAverage S g:=by
  let G:=Equiv.Perm {a // a∈S}
  apply lp.ext;funext B
  unfold actualLocalPermutationAverage actualLocalPermutationLp
  change (((Fintype.card G:ℂ)⁻¹) • (∑e:G,actualCloudPermutationLp (Equiv.Perm.ofSubtype e) g):GlobalCloudL2)
    (B.map (Equiv.Perm.ofSubtype d).symm.toEmbedding)=_
  simp only [lp.coeFn_smul,lp.coeFn_sum,Pi.smul_apply,Finset.sum_apply]
  congr 1
  have h (e:G):actualCloudPermutationLp (Equiv.Perm.ofSubtype e) g (B.map (Equiv.Perm.ofSubtype d).symm.toEmbedding)=
      actualCloudPermutationLp (Equiv.Perm.ofSubtype (d*e)) g B:=by
    change actualCloudPermutationLp (Equiv.Perm.ofSubtype d) (actualCloudPermutationLp (Equiv.Perm.ofSubtype e) g) B=_
    rw [actualCloudPermutationLpComp,map_mul]
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.mulLeft d) (fun e:G=>actualCloudPermutationLp (Equiv.Perm.ofSubtype e) g B)

theorem actualLocalPermutationLiftSwap (S:Finset Site) (a b:Site) (ha:a∈S) (hb:b∈S):
    Equiv.Perm.ofSubtype (Equiv.swap (⟨a,ha⟩:{a // a∈S}) ⟨b,hb⟩)=Equiv.swap a b:=by
  apply Equiv.ext
  intro x
  by_cases hx:x∈S
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    by_cases hxa:x=a
    · subst x;rw [show (⟨a,hx⟩:{a // a∈S})=⟨a,ha⟩ from Subtype.ext rfl,Equiv.swap_apply_left,Equiv.swap_apply_left]
    · by_cases hxb:x=b
      · subst x;rw [show (⟨b,hx⟩:{a // a∈S})=⟨b,hb⟩ from Subtype.ext rfl,Equiv.swap_apply_right,Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h=>hxa (congrArg Subtype.val h)) (fun h=>hxb (congrArg Subtype.val h)),Equiv.swap_apply_of_ne_of_ne hxa hxb]
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx,Equiv.swap_apply_of_ne_of_ne (fun h=>hx (by simpa [h] using ha)) (fun h=>hx (by simpa [h] using hb))]

theorem actualLocalAverageSwapInvariant (S:Finset Site) (a b:Site) (ha:a∈S) (hb:b∈S) (g:GlobalCloudL2):
    actualCloudPermutationLp (Equiv.swap a b) (actualLocalPermutationAverage S g)=actualLocalPermutationAverage S g:=by
  have h:=actualLocalPermutationAverageInvariant S (Equiv.swap ⟨a,ha⟩ ⟨b,hb⟩) g
  unfold actualLocalPermutationLp at h
  rwa [actualLocalPermutationLiftSwap S a b ha hb] at h

#print axioms actualLocalPermutationAverageInvariant
#print axioms actualLocalAverageSwapInvariant
end
end ASEPTwoPin
