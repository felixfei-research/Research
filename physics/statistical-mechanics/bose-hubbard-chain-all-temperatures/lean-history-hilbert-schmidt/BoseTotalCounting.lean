import BoseShuffleCounts

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000

abbrev LengthSplits (k : ℕ) := { mn : Fin (k+1) × Fin (k+1) // mn.1.val + mn.2.val = k }
abbrev ValidPairShuffle (m n : ℕ) := {p : Equiv.Perm (Fin (m+n)) // validShuffle m n p}

instance (m n : ℕ) : Fintype (ValidPairShuffle m n) := by
  classical
  exact Fintype.ofFinite _

def fullShuffleLabel (k : ℕ) (sp : Σ mn : LengthSplits k, ValidPairShuffle mn.val.1.val mn.val.2.val) :
    Fin k → Bool :=
  fun i => inLeft sp.2.val (Fin.cast sp.1.property.symm i)

theorem fullShuffleLabel_card_left (k : ℕ)
    (sp : Σ mn : LengthSplits k, ValidPairShuffle mn.val.1.val mn.val.2.val) :
    Fintype.card { i : Fin k // fullShuffleLabel k sp i = true } = sp.1.val.1.val := by
  let m := sp.1.val.1.val
  let n := sp.1.val.2.val
  let p := sp.2.val
  have h : Function.Injective (leftIndex m n p) := sp.2.property.1.injective
  let e : {i : Fin k // fullShuffleLabel k sp i = true} ≃ range (leftIndex m n p) :=
    Equiv.subtypeEquiv (Fin.castOrderIso sp.1.property.symm).toEquiv
      (fun i => inLeft_iff_range p _)
  exact (Fintype.card_congr (e.trans (Equiv.ofInjective _ h).symm)).trans (Fintype.card_fin _)

theorem fullShuffleLabel_inj (k : ℕ) :
    Function.Injective (fullShuffleLabel k) := by
  rintro ⟨⟨⟨a,b⟩,hab⟩,⟨p,hp⟩⟩ ⟨⟨⟨c,d⟩,hcd⟩,⟨q,hq⟩⟩ he
  have H := congrArg (fun f : Fin k → Bool => Fintype.card {i : Fin k // f i = true}) he
  change Fintype.card {i : Fin k // fullShuffleLabel k ⟨⟨(a,b),hab⟩,⟨p,hp⟩⟩ i = true} =
    Fintype.card {i : Fin k // fullShuffleLabel k ⟨⟨(c,d),hcd⟩,⟨q,hq⟩⟩ i = true} at H
  rw [fullShuffleLabel_card_left,fullShuffleLabel_card_left] at H
  have hac : a=c := Fin.ext H
  subst c
  have hbd : b=d := Fin.ext (by simpa using Nat.add_left_cancel (hab.trans hcd.symm))
  subst d
  have he' : inLeft p = inLeft q := by
    funext i
    have e := congrFun he (Fin.cast hab i)
    simpa [fullShuffleLabel] using e
  have h : p=q := shuffle_encoding_injective hp hq he'
  subst q
  rfl

theorem fullShuffle_count_le (k : ℕ) :
    Fintype.card (Σ mn : LengthSplits k, ValidPairShuffle mn.val.1.val mn.val.2.val) ≤ 2^k := by
  calc
    _ ≤ Fintype.card (Fin k → Bool) := Fintype.card_le_of_injective _ (fullShuffleLabel_inj k)
    _ = _ := by simp [Fintype.card_fun]

end BoseTransfer
