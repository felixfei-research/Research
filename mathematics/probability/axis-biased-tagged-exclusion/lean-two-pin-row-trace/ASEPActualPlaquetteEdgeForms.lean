import ASEPActualPlaquetteOverlap
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open ASEPPlaquette

def latticeSkewTerm (f g:Finset Site→ℂ) (x y:Site) (C:Finset Site) : ℂ :=
  if x∈C ∧ y∉C then star (g C)*f (swapSet x y C)-star (g (swapSet x y C))*f C else 0

def latticeEdgeSkew (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (x y:Site) : ℂ := ∑ C∈S,latticeSkewTerm f g x y C

theorem latticeSkew_outside (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) (x y:Site) (C:Finset Site) (hc:C∉S) : latticeSkewTerm f g x y C=0 := by
  simp [latticeSkewTerm,hf C hc,hg C hc]

theorem latticeSkew_swap_neg (f g:Finset Site→ℂ) (x y:Site) (C:Finset Site) :
    latticeSkewTerm f g y x (swapSet x y C)=-latticeSkewTerm f g x y C := by
  unfold latticeSkewTerm
  rw [swapSet_symm y x,swapSet_inv]
  simp [swapSet_mem]
  split_ifs <;> ring

theorem latticeEdgeSkew_reverse (f g:Finset Site→ℂ) (S:Finset (Finset Site)) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) (x y:Site) :
    latticeEdgeSkew f g S y x=-latticeEdgeSkew f g S x y := by
  classical
  let U:=S∪S.image (swapSet x y)
  have hsub:S⊆U:=fun C hC=>Finset.mem_union.mpr (Or.inl hC)
  have hU:∀ C∈U,swapSet x y C∈U:=by
    intro C hC;rcases Finset.mem_union.mp hC with h|h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨C,h,rfl⟩))
    · obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp h
      rw [swapSet_inv];exact Finset.mem_union.mpr (Or.inl hB)
  have he (a b:Site): latticeEdgeSkew f g S a b=latticeEdgeSkew f g U a b:=by
    unfold latticeEdgeSkew;apply Finset.sum_subset hsub
    intro C hC hCS;exact latticeSkew_outside f g S hf hg a b C hCS
  rw [he y x,he x y]
  unfold latticeEdgeSkew
  rw [←Finset.sum_neg_distrib]
  symm
  apply Finset.sum_bij' (fun C _=>swapSet x y C) (fun C _=>swapSet x y C)
  · exact hU
  · exact hU
  · exact fun C _=>swapSet_inv x y C
  · exact fun C _=>swapSet_inv x y C
  · intro C hC;exact (latticeSkew_swap_neg f g x y C).symm

def sectorClouds (n:ℕ) (j:ℕ) (S:Finset (Finset Site)) : Finset (Σ _ : Finset Site,State) :=
  (S.image (outside j)).sigma (fun A=>sector (n-A.card))

theorem plaqueTerm_lift (f g:Finset Site→ℂ) (j:ℕ) (A:Finset Site) (B:State) (ha:Disjoint A (qVertices j)) (i:Fin 4) :
    (if occupiedMove i B then star (g (liftCloud j A B))*f (liftCloud j A (lswap i B))-star (g (liftCloud j A (lswap i B)))*f (liftCloud j A B) else 0)=
    latticeSkewTerm f g (qSite j i) (qSite j (next i)) (liftCloud j A B) := by
  unfold latticeSkewTerm occupiedMove
  simp [lift_mem_inside j A B ha,swap_liftCloud j A B ha i]

theorem actualPerPlaquetteForm (n:ℕ) (j:ℕ) (S:Finset (Finset Site)) (f g:Finset Site→ℂ)
    (hcard:∀ C∈S,C.card=n) (hf:∀ C∉S,f C=0) (hg:∀ C∉S,g C=0) :
    (∑ A∈S.image (outside j),localSkew (n-A.card) (fun B=>f (liftCloud j A B)) (fun B=>g (liftCloud j A B)))=
      ∑ i:Fin 4,latticeEdgeSkew f g S (qSite j i) (qSite j (next i)) := by
  classical
  unfold localSkew
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi
  let H:=sectorClouds n j S
  let F:=H.filter (fun e=>liftCloud j e.1 e.2∈S)
  have hl : ∀ A∈S.image (outside j),Disjoint A (qVertices j) := by
    intro A hA;obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hA;exact outside_disjoint _ _
  have hterm : (∑ A∈S.image (outside j),∑ B∈sector (n-A.card),if occupiedMove i B then star (g (liftCloud j A B))*f (liftCloud j A (lswap i B))-star (g (liftCloud j A (lswap i B)))*f (liftCloud j A B) else 0)=
      ∑ e∈H,latticeSkewTerm f g (qSite j i) (qSite j (next i)) (liftCloud j e.1 e.2) := by
    symm
    simp only [H,sectorClouds,Finset.sum_sigma]
    apply Finset.sum_congr rfl;intro A hA
    apply Finset.sum_congr rfl;intro B hB
    exact (plaqueTerm_lift f g j A B (hl A hA) i).symm
  rw [hterm]
  have hfilter : (∑ e∈F,latticeSkewTerm f g (qSite j i) (qSite j (next i)) (liftCloud j e.1 e.2))=
      ∑ e∈H,latticeSkewTerm f g (qSite j i) (qSite j (next i)) (liftCloud j e.1 e.2) := by
    simp only [F,Finset.sum_filter]
    apply Finset.sum_congr rfl;intro e he
    split_ifs with h
    ·rfl
    ·exact (latticeSkew_outside f g S hf hg _ _ _ h).symm
  rw [←hfilter]
  unfold latticeEdgeSkew
  apply Finset.sum_bij (fun e _=>liftCloud j e.1 e.2)
  · intro e he;exact (Finset.mem_filter.mp he).2
  · intro e he e' he' hh
    have ha:=hl e.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp he).1).1
    have ha':=hl e'.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp he').1).1
    have hpair := lift_injective j (x₁:=(e.1,e.2)) (x₂:=(e'.1,e'.2)) ha ha' hh
    rcases e with ⟨A,B⟩;rcases e' with ⟨A',B'⟩
    have hA:=congrArg Prod.fst hpair;have hB:=congrArg Prod.snd hpair
    simp only at hA hB;subst A';subst B';rfl
  · intro C hC
    let e:Σ _ : Finset Site,State:=⟨outside j C,inside j C⟩
    have he:liftCloud j e.1 e.2=C:=lift_reconstruct j C
    have ha:Disjoint e.1 (qVertices j):=outside_disjoint j C
    have hca:=lift_card j e.1 e.2 ha
    rw [he,hcard C hC] at hca
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨C,hC,rfl⟩,?_⟩,by rwa [he]⟩,he⟩
    simp only [sector,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  · intro e he;rfl

#print axioms latticeEdgeSkew_reverse
#print axioms actualPerPlaquetteForm
end
end ASEPTwoPin
