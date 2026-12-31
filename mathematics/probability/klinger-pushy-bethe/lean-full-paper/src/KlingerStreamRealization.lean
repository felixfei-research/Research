import KlingerLabelExposure

noncomputable section
open Set Classical
namespace PushyBethe
variable {ι : Type*}

def streamHistory (w : ℕ→Bool) (n : ℕ) : List Bool := List.ofFn (fun j : Fin n=>w j)

theorem streamHistory_length (w : ℕ→Bool) (n : ℕ) : (streamHistory w n).length=n := by simp [streamHistory]

theorem streamHistory_take (w : ℕ→Bool) {m n : ℕ} (h : m≤n) :
    (streamHistory w n).take m=streamHistory w m := by
  apply List.ext_getElem
  · simp [streamHistory,min_eq_left h]
  · intro i hi1 hi2
    simp only [streamHistory,List.getElem_take,List.getElem_ofFn]

theorem streamHistory_succ (w : ℕ→Bool) (n : ℕ) :
    streamHistory w (n+1)=streamHistory w n++[w n] := by
  apply List.ext_getElem
  · simp [streamHistory]
  · intro i hi hj
    have hi' : i<n+1 := by simpa [streamHistory] using hi
    by_cases h:i<n
    · have h1 : i<(streamHistory w n).length := by simpa [streamHistory] using h
      rw [List.getElem_append_left h1]
      simp only [streamHistory,List.getElem_ofFn]
    · have hi0:i=n:=by omega
      subst i
      simp only [streamHistory,List.getElem_ofFn]
      rw [List.getElem_append_right (by simp)]
      simp

theorem streamSite_inj (R : FreshExposure ι) (w : ℕ→Bool) :
    Function.Injective (fun n => R.site (streamHistory w n)) := by
  intro i j h
  rcases lt_trichotomy i j with hl|he|hl
  · exact False.elim (R.fresh (streamHistory w j) i (by simpa [streamHistory] using hl)
      (streamHistory_take w hl.le ▸ h))
  · exact he
  · exact False.elim (R.fresh (streamHistory w i) j (by simpa [streamHistory] using hl)
      (streamHistory_take w hl.le ▸ h.symm))

def streamRealization (R : FreshExposure ι) (w : ℕ→Bool) : ι→Bool :=
  fun a=>if h:∃ n,R.site (streamHistory w n)=a then w (Classical.choose h) else false

theorem streamRealization_read (R : FreshExposure ι) (w : ℕ→Bool) (n : ℕ) :
    streamRealization R w (R.site (streamHistory w n))=w n := by
  unfold streamRealization
  let h : ∃ j,R.site (streamHistory w j)=R.site (streamHistory w n) := ⟨n,rfl⟩
  rw [dif_pos h,streamSite_inj R w (Classical.choose_spec h)]

theorem exposureHistory_realization (R : FreshExposure ι) (w : ℕ→Bool) (n : ℕ) :
    exposureHistory R (streamRealization R w) n=streamHistory w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exposureHistory,ih,streamRealization_read,streamHistory_succ]

theorem exposureStream_realization (R : FreshExposure ι) (w : ℕ→Bool) :
    exposureStream R (streamRealization R w)=w := by
  funext n
  unfold exposureStream
  rw [exposureHistory_realization,streamRealization_read]

theorem exposureHistory_streamHistory (R : FreshExposure ι) (ω : ι→Bool) (n : ℕ) :
    exposureHistory R ω n=streamHistory (exposureStream R ω) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [streamHistory_succ,←ih,exposureHistory]
    rfl

theorem original_agrees_realization_read (R : FreshExposure ι) (ω : ι→Bool) (n : ℕ) :
    streamRealization R (exposureStream R ω) (R.site (exposureHistory R ω n)) =
      ω (R.site (exposureHistory R ω n)) := by
  rw [exposureHistory_streamHistory,streamRealization_read,←exposureHistory_streamHistory]
  rfl

#print axioms exposureStream_realization
#print axioms original_agrees_realization_read
end PushyBethe
