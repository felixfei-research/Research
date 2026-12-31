import KlingerRaneyShift

noncomputable section
open scoped BigOperators
namespace PushyBethe

abbrev VacancyWord (L m : ℕ) := {w : Fin L → Bool //
  (Finset.univ.filter fun j => w j = true).card=m}

def vacancyWordEquivSubsets (L m : ℕ) :
    VacancyWord L m ≃ {s : Finset (Fin L) // s.card=m} where
  toFun w := ⟨Finset.univ.filter (fun j => w.val j=true),w.property⟩
  invFun s := ⟨fun j => decide (j∈s.val),by
    have he : Finset.univ.filter (fun j : Fin L => decide (j∈s.val)=true)=s.val := by
      ext j; simp
    rw [he]; exact s.property⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    cases h : w.val j <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    ext j
    simp

theorem vacancyWord_card (L m : ℕ) : Nat.card (VacancyWord L m)=L.choose m := by
  rw [Nat.card_congr (vacancyWordEquivSubsets L m)]
  let e : {s : Finset (Fin L) // s.card=m} ≃
      {s // s∈(Finset.univ : Finset (Fin L)).powersetCard m} :=
    Equiv.subtypeEquivRight (fun s => by simp)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

def vacancyNegInc (D : ℕ) (bit : Bool) : ℤ :=
  if bit then 1-(D:ℤ) else 1

theorem vacancyNegInc_le_one {D : ℕ} (b : Bool) : vacancyNegInc D b≤1 := by
  cases b <;> simp [vacancyNegInc]

theorem vacancyNegInc_sum {L m D : ℕ} (w : VacancyWord L m) :
    (∑ j,vacancyNegInc D (w.val j))=(L:ℤ)-(D:ℤ)*m := by
  have he : ∀ j : Fin L, vacancyNegInc D (w.val j)=1-(if w.val j=true then (D:ℤ) else 0) := by
    intro j; cases h:w.val j <;> simp [vacancyNegInc,h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  rw [←Finset.sum_filter]
  simp [w.property,mul_comm]

variable {L m : ℕ} [NeZero L]

def rotateVacancyWord (w : VacancyWord L m) (i : Fin L) : VacancyWord L m := by
  refine ⟨fun j => w.val (i+j),?_⟩
  have hsum := Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin L => if w.val j=true then (1:ℕ) else 0)
  rw [←Finset.sum_filter,←Finset.sum_filter] at hsum
  simpa [w.property] using hsum

theorem rotateVacancyWord_val (w : VacancyWord L m) (i j : Fin L) :
    (rotateVacancyWord w i).val j=w.val (i+j) := rfl

theorem rotateVacancyWord_cancel (w : VacancyWord L m) (i : Fin L) :
    rotateVacancyWord (rotateVacancyWord w i) (-i)=w := by
  apply Subtype.ext
  funext j
  simp [rotateVacancyWord_val,←add_assoc]

def rotateVacancyEquiv (i : Fin L) : VacancyWord L m ≃ VacancyWord L m where
  toFun w := rotateVacancyWord w i
  invFun w := rotateVacancyWord w (-i)
  left_inv := fun w => rotateVacancyWord_cancel w i
  right_inv := fun w => by simpa using rotateVacancyWord_cancel w (-i)

#print axioms vacancyWord_card
#print axioms vacancyNegInc_sum
#print axioms rotateVacancyEquiv
end PushyBethe
