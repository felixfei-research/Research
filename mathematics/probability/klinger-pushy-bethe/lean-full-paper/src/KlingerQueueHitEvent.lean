import KlingerQueueExtinction

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

theorem streamQueueAt_shift (D C n : ℕ) (w : ℕ→Bool) (hC : 0<C) :
    streamQueueAt D C w (n+1)=streamQueueAt D (C-1+if w 0 then D else 0)
      (fun j=>w (j+1)) n := by
  unfold streamQueueAt
  rw [Finset.sum_range_succ']
  cases h:w 0 <;> simp [vacancyNegInc,h,Nat.cast_sub (by omega : 1≤C)] <;> ring

theorem queueHit_iff_first (D n C : ℕ) (w : ℕ→Bool) :
    w∈queueHit D n C ↔ ∃ N≤n,w∈streamFirstStop D C N := by
  induction n generalizing C w with
  | zero =>
    simp [queueHit,streamFirstStop,streamQueueAt_zero]
  | succ n ih =>
    by_cases hC:C=0
    · subst C
      constructor
      · intro _
        exact ⟨0,by omega,by simp [streamFirstStop,streamQueueAt_zero]⟩
      · intro _; simp [queueHit]
    · rw [queueHit,if_neg hC,mem_setOf_eq,ih]
      have hCp : 0<C := Nat.pos_of_ne_zero hC
      constructor
      · rintro ⟨N,hN,h⟩
        refine ⟨N+1,by omega,?_,?_⟩
        · rw [streamQueueAt_shift D C N w hCp]; exact h.1
        · intro j hj
          cases j with
          | zero => simpa [streamQueueAt_zero] using hCp
          | succ j =>
            rw [streamQueueAt_shift D C j w hCp]
            exact h.2 j (by omega)
      · rintro ⟨N,hN,h⟩
        cases N with
        | zero =>
          have he:=h.1
          rw [streamQueueAt_zero] at he
          exact False.elim (hC (by exact_mod_cast he))
        | succ N =>
          refine ⟨N,by omega,?_,?_⟩
          · rw [←streamQueueAt_shift D C N w hCp]; exact h.1
          · intro j hj
            rw [←streamQueueAt_shift D C j w hCp]
            exact h.2 (j+1) (by omega)

def queueEventuallyHits (D C : ℕ) : Set (ℕ→Bool) := ⋃ n,queueHit D n C

theorem queueEventuallyHits_first (D C : ℕ) :
    queueEventuallyHits D C=⋃ N,streamFirstStop D C N := by
  ext w
  simp only [queueEventuallyHits,mem_iUnion,queueHit_iff_first]
  constructor
  · rintro ⟨n,N,hN,h⟩; exact ⟨N,h⟩
  · rintro ⟨N,h⟩; exact ⟨N,N,le_rfl,h⟩

theorem queueEventuallyHits_probability (D C : ℕ) (p : ℝ≥0) (hp : p≤1) :
    (vacancyStreamLaw p hp (queueEventuallyHits D C)).toReal=eventualHitProb D C p hp := by
  have hmono : Monotone (queueHit D · C) :=
    monotone_nat_of_le_succ fun n=>queueHit_mono_succ D n C
  have ht := tendsto_measure_iUnion_atTop (μ:=vacancyStreamLaw p hp) hmono
  have ht' := (ENNReal.continuousAt_toReal (measure_ne_top (vacancyStreamLaw p hp) _)).tendsto.comp ht
  exact tendsto_nhds_unique ht' (hitProb_tendsto D C p hp)

#print axioms queueHit_iff_first
#print axioms queueEventuallyHits_first
#print axioms queueEventuallyHits_probability
end PushyBethe
