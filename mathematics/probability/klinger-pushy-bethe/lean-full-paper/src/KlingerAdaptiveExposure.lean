import KlingerStreamStopping

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

variable {ι : Type*}

/-- A deterministic adaptive choice of a fresh site after any finite history;
independent route randomness can be held fixed as a parameter of the rule. -/
structure FreshExposure (ι : Type*) where
  site : List Bool → ι
  fresh : ∀ (h : List Bool) (i : ℕ), i<h.length → site (h.take i)≠site h

def exposureHistory (R : FreshExposure ι) (ω : ι → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => let h := exposureHistory R ω n
           h ++ [ω (R.site h)]

theorem exposureHistory_length (R : FreshExposure ι) (ω : ι → Bool) (n : ℕ) :
    (exposureHistory R ω n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [exposureHistory,ih]

theorem exposureHistory_take (R : FreshExposure ι) (ω : ι → Bool) {m n : ℕ}
    (hm : m≤n) : (exposureHistory R ω n).take m=exposureHistory R ω m := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    rcases lt_or_eq_of_le hm with h|h
    · rw [exposureHistory,List.take_append_of_le_length]
      · exact ih (by omega)
      · rw [exposureHistory_length]; omega
    · subst m
      apply List.take_of_length_le
      rw [exposureHistory_length]

theorem exposureHistory_get (R : FreshExposure ι) (ω : ι → Bool) {n : ℕ}
    (i : Fin n) :
    (exposureHistory R ω n)[i.val]'(by rw [exposureHistory_length];exact i.isLt)
      = ω (R.site (exposureHistory R ω i.val)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases hi : i.val<n
    · simp only [exposureHistory]
      rw [List.getElem_append_left]
      · exact ih ⟨i.val,hi⟩
    · have he : i.val=n := by have := i.isLt; omega
      simp only [exposureHistory]
      rw [List.getElem_append_right]
      · simp [he,exposureHistory_length]
      · rw [exposureHistory_length]; omega

def fixedHistorySite (R : FreshExposure ι) (h : List Bool) (j : Fin h.length) : ι :=
  R.site (h.take j.val)

theorem fixedHistorySite_injective (R : FreshExposure ι) (h : List Bool) :
    Function.Injective (fixedHistorySite R h) := by
  intro i j he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt|he'|hgt
  · exfalso
    have hlen : (h.take j.val).length=j.val := by simp [List.length_take,min_eq_left j.isLt.le]
    have hh := R.fresh (h.take j.val) i.val (by omega)
    rw [List.take_take,min_eq_left hlt.le] at hh
    exact hh he
  · exact he'
  · exfalso
    have hlen : (h.take i.val).length=i.val := by simp [List.length_take,min_eq_left i.isLt.le]
    have hh := R.fresh (h.take i.val) j.val (by omega)
    rw [List.take_take,min_eq_left hgt.le] at hh
    exact hh he.symm

theorem exposureHistory_iff (R : FreshExposure ι) (ω : ι → Bool) (h : List Bool) :
    exposureHistory R ω h.length=h ↔
      ∀ j : Fin h.length, ω (fixedHistorySite R h j)=h.get j := by
  constructor
  · intro he j
    have ht := exposureHistory_take R ω (m:=j.val) (n:=h.length) j.isLt.le
    rw [he] at ht
    have hg := exposureHistory_get R ω j
    unfold fixedHistorySite
    rw [ht]
    simpa [he] using hg.symm
  · intro he
    induction h using List.reverseRecOn with
    | nil => rfl
    | append_singleton h b ih =>
      have hp : ∀ j : Fin h.length, ω (fixedHistorySite R h j)=h.get j := by
        intro j
        have hh := he ⟨j.val,by simp; have := j.isLt; omega⟩
        simpa [fixedHistorySite,List.take_append_of_le_length j.isLt.le,
          List.getElem_append_left j.isLt] using hh
      have hh : exposureHistory R ω h.length=h := ih hp
      have hb := he ⟨h.length,by simp⟩
      have hb' : ω (R.site h)=b := by
        simpa [fixedHistorySite,List.take_append_of_le_length,
          List.getElem_append_right] using hb
      simp [exposureHistory,hh,hb']

#print axioms exposureHistory_take
#print axioms exposureHistory_get
#print axioms fixedHistorySite_injective
#print axioms exposureHistory_iff
end PushyBethe
