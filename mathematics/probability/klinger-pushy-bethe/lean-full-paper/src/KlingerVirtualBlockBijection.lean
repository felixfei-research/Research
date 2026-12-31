import KlingerVirtualLabelReadback

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def virtualBlockSite (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n i : ℕ) : Address :=
  ((virtualRun hb r η (n+i)).machine.next).elim id (fun _=>[])

theorem virtualBlockSite_exact (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (R : ReadBlock b k) (hR:(virtualRun hb r η n).machine=.reading R)
    (i : ℕ) (hi:i<R.remaining.card) :
    (virtualRun hb r η (n+i)).machine.next=Sum.inl (virtualBlockSite hb r η n i) ∧
      virtualBlockSite hb r η n i∈R.plan.sites := by
  obtain ⟨R',hM,hP,_,_,_⟩:=virtualBlock_partial hb r η n R hR i hi
  unfold virtualBlockSite
  rw [hM]
  exact ⟨rfl,hP ▸ R'.remaining_subset R'.nextAddress_mem⟩

theorem virtualBlockSite_injective (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (R : ReadBlock b k) (hR:(virtualRun hb r η n).machine=.reading R) :
    Function.Injective (fun i : Fin R.remaining.card=>virtualBlockSite hb r η n i.val) := by
  intro i j h
  have hi := (virtualBlockSite_exact hb r η n R hR i.val i.isLt).1
  have hj := (virtualBlockSite_exact hb r η n R hR j.val j.isLt).1
  have he : n+i.val=n+j.val := virtualPhysicalNext_injective hb r η (hi.trans ((congrArg Sum.inl h).trans hj.symm))
  exact Fin.ext (by omega)

theorem virtualBlockSite_surjective (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (B : VacancyBlock b k) (hR:(virtualRun hb r η n).machine=.reading (ReadBlock.start B))
    (a : Address) (ha:a∈B.sites) :
    ∃ i<B.sites.card,virtualBlockSite hb r η n i=a := by
  let f (i : Fin B.sites.card) : {a // a∈B.sites} :=
    ⟨virtualBlockSite hb r η n i.val,(virtualBlockSite_exact hb r η n _ hR i.val i.isLt).2⟩
  have hf : Function.Injective f := by
    intro i j he
    exact virtualBlockSite_injective hb r η n _ hR (congrArg Subtype.val he)
  have hsurj : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivFinOfCardEq (by simp : Fintype.card {a // a∈B.sites}=B.sites.card)).symm).mp hf
  obtain ⟨i,hi⟩:=hsurj ⟨a,ha⟩
  exact ⟨i.val,i.isLt,congrArg Subtype.val hi⟩

theorem virtualBlockSite_bit (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (R : ReadBlock b k) (hR:(virtualRun hb r η n).machine=.reading R)
    (i : ℕ) (hi:i<R.remaining.card) :
    virtualPhysicalField hb r η (Sum.inl (virtualBlockSite hb r η n i)) =
      η (Sum.inl ((virtualRun hb r η n).ledger.parent++[(virtualRun hb r η n).ledger.index+i])) := by
  rw [←(virtualBlockSite_exact hb r η n R hR i hi).1,virtualRun_actual_bit,
    virtualBlock_index hb r η n R hR i hi]

theorem virtualToken_label_in_block (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) (n : ℕ) (R : ReadBlock b k) (hR:(virtualRun hb r η n).machine=.reading R)
    (i : ℕ) (hi:i<R.remaining.card) (hv:n+i<blockTime b k v.val)
    (hsite:virtualBlockSite hb r η n i=v.site) :
    virtualTokenLabel v=(virtualRun hb r η n).ledger.parent++[(virtualRun hb r η n).ledger.index+i] := by
  have hs := (virtualBlockSite_exact hb r η n R hR i hi).1
  rw [hsite] at hs
  have hL := (virtualLabel_read_at_consumption hb r η v (n+i) hv hs).1
  rw [virtualBlock_index hb r η n R hR i hi] at hL
  exact (Sum.inl.inj hL).symm

#print axioms virtualBlockSite_surjective
#print axioms virtualBlockSite_bit
#print axioms virtualToken_label_in_block
end PushyBethe
