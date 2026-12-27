import FrohlichActualClusterOrbit
/-! Exact partition stabilizers. Nonzero terms of two different
assignments cannot overlap when both electron and phonon supports
are disjoint. The proof reconstructs the two block permutations on
the entire label sets. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]

theorem cluster_sumCongr_of_preserves (π:Equiv.Perm (ι⊕κ))
    (hL:∀i:ι,∃j:ι,π (Sum.inl i)=Sum.inl j)
    (hR:∀i:κ,∃j:κ,π (Sum.inr i)=Sum.inr j):
    ∃σ:Equiv.Perm ι,∃τ:Equiv.Perm κ,π=Equiv.sumCongr σ τ:=by
  let f:ι→ι:=fun i=>Classical.choose (hL i)
  let g:κ→κ:=fun j=>Classical.choose (hR j)
  have hf(i:ι):π (Sum.inl i)=Sum.inl (f i):=Classical.choose_spec (hL i)
  have hg(j:κ):π (Sum.inr j)=Sum.inr (g j):=Classical.choose_spec (hR j)
  have hfI:Injective f:=by
    intro i j hij
    apply Sum.inl.inj (β:=κ)
    apply π.injective
    rw [hf,hf,hij]
  have hgI:Injective g:=by
    intro i j hij
    apply Sum.inr.inj (α:=ι)
    apply π.injective
    rw [hg,hg,hij]
  let σ:Equiv.Perm ι:=Equiv.ofBijective f ⟨hfI,Finite.surjective_of_injective hfI⟩
  let τ:Equiv.Perm κ:=Equiv.ofBijective g ⟨hgI,Finite.surjective_of_injective hgI⟩
  refine ⟨σ,τ,?_⟩
  ext i
  cases i with
  | inl i=>exact hf i
  | inr j=>exact hg j

theorem cluster_sign_block (σ:Equiv.Perm ι)(τ:Equiv.Perm κ):
    clusterSign (Equiv.sumCongr σ τ)=clusterSign σ*clusterSign τ:=by
  simp [clusterSign,Equiv.Perm.sign_sumCongr]

/-- A physical position assignment taking the two disjoint values in
both the original partition and the permuted partition must preserve
each label block. -/
theorem cluster_block_perm_of_disjoint
    (A B:Set PhysSpace)(hAB:Disjoint A B)(X:(ι⊕κ)→PhysSpace)(π:Equiv.Perm (ι⊕κ))
    (hL:∀i:ι,X (Sum.inl i)∈A)(hR:∀j:κ,X (Sum.inr j)∈B)
    (hL':∀i:ι,X (π (Sum.inl i))∈A)(hR':∀j:κ,X (π (Sum.inr j))∈B):
    ∃σ:Equiv.Perm ι,∃τ:Equiv.Perm κ,π=Equiv.sumCongr σ τ:=by
  apply cluster_sumCongr_of_preserves π
  · intro i
    cases h:π (Sum.inl i) with
    | inl j=>exact ⟨j,rfl⟩
    | inr j=>
      have H:=hL' i
      rw [h] at H
      exact (Set.disjoint_left.mp hAB H (hR j)).elim
  · intro i
    cases h:π (Sum.inr i) with
    | inr j=>exact ⟨j,rfl⟩
    | inl j=>
      have H:=hR' i
      rw [h] at H
      exact (Set.disjoint_left.mp hAB (hL j) H).elim

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_block_perm_of_disjoint
#print axioms NeutralFrohlichFock.cluster_sign_block
