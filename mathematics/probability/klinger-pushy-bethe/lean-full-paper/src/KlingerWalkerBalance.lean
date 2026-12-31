import KlingerWalkerAverage
noncomputable section
open Set Classical
open scoped BigOperators
namespace PushyBethe

theorem feasibleNeighbors_root (b : ℕ) (W : Set Address) :
    feasibleNeighbors b W []=walkChildren b W [] := by simp [feasibleNeighbors,treeNeighbors,walkChildren]

theorem feasibleNeighbors_parent (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    {a : Address} (ha:a∈W) (hn:a≠[]) :
    feasibleNeighbors b W a=insert a.dropLast (walkChildren b W a) := by
  have hp:=hW.2.2 a ha _ (parent_prefix a)
  ext y
  simp [feasibleNeighbors,treeNeighbors,hn,walkChildren]
  constructor
  · rintro ⟨h,hW'⟩
    exact h.elim Or.inl (fun h=>Or.inr ⟨h,hW'⟩)
  · rintro (rfl|⟨h,h'⟩)
    · exact ⟨Or.inl rfl,hp⟩
    · exact ⟨Or.inr h,h'⟩

theorem walker_defect_mean (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address)
    (f : Address→ℝ) :
    (∑ u : WalkerSeed b,f (walkNext b W c a u))/((b+1).factorial:ℝ) =
      f a + (∑ y∈feasibleNeighbors b W a,(f y-f a))/(proposalSet b W c a).card := by
  let F:=proposalSet b W c a
  let G:=feasibleNeighbors b W a
  have hsub:G⊆F := fun y hy=>chooseProposal_contains_feasible b W c a y hy
  have hd:0<(F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (proposalSet_nonempty b W c a)
  have hh : ∀ u : WalkerSeed b, f (walkNext b W c a u)=(if chooseProposal b W c a u∈G then f (chooseProposal b W c a u) else f a) := by
    intro u; unfold walkNext; change f (if chooseProposal b W c a u∈G then _ else _) = _; split_ifs <;> rfl
  simp_rw [hh]
  rw [chooseProposal_sum b W c a (fun y=>if y∈G then f y else f a)]
  change (∑ y∈F,(if y∈G then f y else f a))/(F.card:ℝ)=_
  have he : (∑ y∈F,(if y∈G then f y else f a)) =
      (F.card:ℝ)*f a+∑ y∈G,(f y-f a) := by
    calc
      _ = ∑ y∈F,(f a + if y∈G then f y-f a else 0) := by
        apply Finset.sum_congr rfl; intro y hy; split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_filter]
        congr 2
        ext y; simp only [Finset.mem_filter]; exact ⟨fun h=>h.2,fun h=>⟨hsub h,h⟩⟩
  rw [he]
  change _= f a+_/(F.card:ℝ)
  field_simp
  rfl

#print axioms walker_defect_mean
end PushyBethe
