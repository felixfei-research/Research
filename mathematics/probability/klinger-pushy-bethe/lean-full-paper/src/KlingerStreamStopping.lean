import KlingerInfiniteBernoulli

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

def streamQueueAt (D C : ℕ) (w : ℕ → Bool) (n : ℕ) : ℤ :=
  (C:ℤ)-∑ j ∈ Finset.range n, vacancyNegInc D (w j)

theorem streamQueueAt_zero (D C : ℕ) (w : ℕ → Bool) :
    streamQueueAt D C w 0=C := by simp [streamQueueAt]

theorem streamQueueAt_succ (D C : ℕ) (w : ℕ → Bool) (n : ℕ) :
    streamQueueAt D C w (n+1)=streamQueueAt D C w n-vacancyNegInc D (w n) := by
  rw [streamQueueAt,Finset.sum_range_succ]
  unfold streamQueueAt
  ring

def streamVacancies (w : ℕ → Bool) (n : ℕ) : ℕ :=
  (Finset.filter (fun j => w j=true) (Finset.range n)).card

theorem streamQueueAt_exact (D C : ℕ) (w : ℕ → Bool) (n : ℕ) :
    streamQueueAt D C w n=(C:ℤ)+(D:ℤ)*(streamVacancies w n)-n := by
  have he : ∀ j : ℕ, vacancyNegInc D (w j)=1-(if w j=true then (D:ℤ) else 0) := by
    intro j; cases h:w j <;> simp [vacancyNegInc,h]
  unfold streamQueueAt streamVacancies
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.sum_filter]
  simp [mul_comm]
  ring

theorem streamVacancies_prefix (w : ℕ → Bool) (L : ℕ) :
    streamVacancies w L =
      (Finset.univ.filter fun j : Fin L => vacancyPrefix L w j=true).card := by
  unfold streamVacancies vacancyPrefix
  apply Finset.card_bij (fun j hj => (⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩ : Fin L))
  · intro j hj; simp [Finset.mem_filter.mp hj |>.2]
  · intro a ha b hb h; exact congrArg Fin.val h
  · intro j hj; exact ⟨j.val,by simpa using (Finset.mem_filter.mp hj).2,by rfl⟩

theorem streamQueueAt_prefix {L m D C : ℕ} {w : ℕ → Bool}
    (v : VacancyWord L m) (hv : v.val=vacancyPrefix L w) {n : ℕ} (hn : n≤L) :
    queueAt D C v n=streamQueueAt D C w n := by
  unfold queueAt streamQueueAt raneyWordPrefix
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j<L := lt_of_lt_of_le (Finset.mem_range.mp hj) hn
  simp [hj',hv,vacancyPrefix]

def streamFirstStop (D C N : ℕ) : Set (ℕ → Bool) :=
  {w | streamQueueAt D C w N=0 ∧ ∀ n<N, 0<streamQueueAt D C w n}

theorem stream_first_stop_iff {D C m : ℕ} (hD : 0<D) :
    streamFirstStop D C (C+D*m)=streamQueueEvent D C (C+D*m) m := by
  let L := C+D*m
  change streamFirstStop D C L=streamQueueEvent D C L m
  ext w
  constructor
  · intro h
    have h0 : streamQueueAt D C w L=0 := h.1
    rw [streamQueueAt_exact] at h0
    have hm : streamVacancies w L=m := by
      have hh : (D:ℤ)*((streamVacancies w L:ℕ):ℤ)=(D:ℤ)*(m:ℤ) := by
        dsimp [L] at h0
        push_cast at h0
        linarith
      have hDn : (D:ℤ)≠0 := by exact_mod_cast hD.ne'
      have he := mul_left_cancel₀ hDn hh
      exact_mod_cast he
    let v : VacancyWord L m :=
      ⟨vacancyPrefix L w,(streamVacancies_prefix w L).symm.trans hm⟩
    refine ⟨v,rfl,?_⟩
    constructor
    · simpa [streamQueueAt_prefix v rfl le_rfl] using h.1
    · intro n hn
      simpa [streamQueueAt_prefix v rfl hn.le] using h.2 n hn
  · rintro ⟨v,hv,hq⟩
    change streamQueueAt D C w L=0 ∧ ∀ n<L,0<streamQueueAt D C w n
    constructor
    · simpa [streamQueueAt_prefix v hv le_rfl] using hq.1
    · intro n hn
      simpa [streamQueueAt_prefix v hv hn.le] using hq.2 n hn

theorem stream_first_stop_probability {D C m : ℕ} (hD : 0<D) (hC : 0<C)
    (p : ℝ≥0) (hp : p≤1) :
    (vacancyStreamLaw p hp (streamFirstStop D C (C+D*m))).toReal =
       (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(C+(D-1)*m) := by
  haveI : NeZero (C+D*m) := ⟨by omega⟩
  rw [stream_first_stop_iff hD,stream_queue_mass hC rfl]
  have he : C+D*m-m=C+(D-1)*m := by
    cases D with
    | zero => omega
    | succ d => rw [Nat.succ_mul]; simp; omega
  rw [he]

#print axioms streamQueueAt_exact
#print axioms stream_first_stop_iff
#print axioms stream_first_stop_probability
end PushyBethe
