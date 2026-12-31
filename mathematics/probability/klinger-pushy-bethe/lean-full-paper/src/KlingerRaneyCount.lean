import KlingerWordCount

noncomputable section
open scoped BigOperators
namespace PushyBethe

variable {L m : ℕ} [NeZero L]

def goodVacancyWord (D : ℕ) (w : VacancyWord L m) : Prop :=
  raneyPositive (fun j => vacancyNegInc D (w.val j))

theorem rotatedGood_count {D C : ℕ} (hC : 0<C) (hL : L=C+D*m)
    (w : VacancyWord L m) :
    Nat.card {i : Fin L // goodVacancyWord D (rotateVacancyWord w i)}=C := by
  let b : Fin L → ℤ := fun j => vacancyNegInc D (w.val j)
  have hs : (∑ j,b j)=(C:ℤ) := by
    rw [show (∑ j,b j)=(L:ℤ)-(D:ℤ)*m by exact vacancyNegInc_sum w]
    have hh : (L:ℤ)=(C:ℤ)+(D:ℤ)*m := by exact_mod_cast hL
    linarith
  have hpos : 0<∑ j,b j := by rw [hs]; exact_mod_cast hC
  have hb : ∀ j,b j≤1 := fun j => vacancyNegInc_le_one _
  let P := wordRaneyPrefix (NeZero.pos L) b hpos hb
  have hcard := P.good_rotation_card
  have hCeq : P.C.toNat=C := by change (∑ j,b j).toNat=C; rw [hs]; simp
  have E : {i : Fin L // goodVacancyWord D (rotateVacancyWord w i)} ≃ P.GoodIndex := by
    change _ ≃ {i : Fin L // P.Good (i.val:ℤ)}
    apply Equiv.subtypeEquivRight
    intro i
    exact (raneyGood_rotate_iff b hpos hb i).symm
  exact (Nat.card_congr E).trans (hcard.trans hCeq)

abbrev GoodPairs (D : ℕ) (L m : ℕ) [NeZero L] :=
  {v : VacancyWord L m × Fin L // goodVacancyWord D (rotateVacancyWord v.1 v.2)}

def goodPairEquiv (D L m : ℕ) [NeZero L] :
    GoodPairs D L m ≃ {w : VacancyWord L m // goodVacancyWord D w} × Fin L where
  toFun v := (⟨rotateVacancyWord v.val.1 v.val.2,v.property⟩,v.val.2)
  invFun v := ⟨(rotateVacancyWord v.1.val (-v.2),v.2),by
    rw [show rotateVacancyWord (rotateVacancyWord v.1.val (-v.2)) v.2=v.1.val by
      simpa using rotateVacancyWord_cancel v.1.val (-v.2)]
    exact v.1.property⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · exact rotateVacancyWord_cancel v.val.1 v.val.2
    · rfl
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      simpa using rotateVacancyWord_cancel v.1.val (-v.2)
    · rfl

def goodPairSigma (D L m : ℕ) [NeZero L] :
    GoodPairs D L m ≃ (Σ w : VacancyWord L m, {i : Fin L // goodVacancyWord D (rotateVacancyWord w i)}) where
  toFun v := ⟨v.val.1,⟨v.val.2,v.property⟩⟩
  invFun v := ⟨(v.1,v.2.val),v.2.property⟩
  left_inv v := by cases v; rfl
  right_inv v := by cases v; rfl

theorem raney_word_count {D C : ℕ} (hC : 0<C) (hL : L=C+D*m) :
    L*Nat.card {w : VacancyWord L m // goodVacancyWord D w}=C*L.choose m := by
  classical
  have h1 := Nat.card_congr (goodPairEquiv D L m)
  have h2 := Nat.card_congr (goodPairSigma D L m)
  rw [Nat.card_prod,Nat.card_fin] at h1
  have hi (w : VacancyWord L m) := rotatedGood_count hC hL w
  rw [Nat.card_sigma] at h2
  simp_rw [hi] at h2
  rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,vacancyWord_card] at h2
  rw [mul_comm L,mul_comm C]
  exact h1.symm.trans h2

#print axioms rotatedGood_count
#print axioms goodPairEquiv
#print axioms raney_word_count
end PushyBethe
