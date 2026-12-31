import KlingerWalkerPaths
noncomputable section
open Set MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PushyBethe

theorem chooseProposal_sum (b : ℕ) (W : Set Address) (c : WalkConvention) (a : Address)
    (f : Address→ℝ) :
    (∑ u : WalkerSeed b,f (chooseProposal b W c a u))/((b+1).factorial:ℝ)=
       (∑ y∈proposalSet b W c a,f y)/(proposalSet b W c a).card := by
  let F:=proposalSet b W c a
  let d:=F.card
  have hd:0<d := Finset.card_pos.mpr (proposalSet_nonempty b W c a)
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hd (proposalSet_card_le b W c a)
  have hk0:0<k := by
    have h:=Nat.factorial_pos (b+1)
    rw [hk] at h
    exact Nat.pos_of_mul_pos_left h
  let e : {x // x∈F} ≃ Fin d := Fintype.equivFinOfCardEq (by simp [d])
  let E : Fin k×Fin d≃WalkerSeed b :=
    (finProdFinEquiv : Fin k×Fin d≃Fin (k*d)).trans (finCongr ((Nat.mul_comm k d).trans hk.symm))
  have hE (j : Fin k) (i : Fin d) : chooseProposal b W c a (E (j,i))=(e.symm i).val := by
    change (e.symm (uniformIndex hd (E (j,i)))).val=_
    congr 2
    apply Fin.ext
    change (i.val+d*j.val)%d=i.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  have hsum : (∑ u : WalkerSeed b,f (chooseProposal b W c a u)) =
      (k:ℝ)*(∑ y∈F,f y) := by
    rw [← E.sum_comp]
    simp_rw [hE]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    congr 1
    calc
      _ = ∑ x : {x // x∈F}, f x.val := e.symm.sum_comp (fun x=>f x.val)
      _ = _ := (Finset.sum_subtype F (fun _=>Iff.rfl) f).symm
  change _ = _ / (d:ℝ)
  rw [hsum,hk,Nat.cast_mul]
  field_simp
  ring

#print axioms chooseProposal_sum
end PushyBethe
