import KlingerWalkerHitting

noncomputable section
open Set MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PushyBethe

theorem walkRun_add (b : ℕ) (W : Set Address) (c : WalkConvention) (m n : ℕ) (x : Address)
    (w : ℕ→WalkerSeed b) :
    walkRun b W c (m+n) x w=walkRun b W c n (walkRun b W c m x w) (fun j=>w (m+j)) := by
  induction m generalizing x w with
  | zero => simp [walkRun]
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega,walkRun]
    rw [ih,walkRun]
    congr 1
    funext j
    congr 1
    omega

theorem walkRun_succ_end (b : ℕ) (W : Set Address) (c : WalkConvention) (n : ℕ) (x : Address)
    (w : ℕ→WalkerSeed b) :
    walkRun b W c (n+1) x w=walkNext b W c (walkRun b W c n x w) (w n) := by
  rw [walkRun_add]
  rfl

theorem hitBefore_path (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (n : ℕ) (x : Address) (w : ℕ→WalkerSeed b) :
    w∈hitBefore b W c A B n x ↔ ∃ j≤n,walkRun b W c j x w∈A ∧
      ∀ i<j,walkRun b W c i x w∉B := by
  induction n generalizing x w with
  | zero => by_cases h:x∈A <;> simp [hitBefore,h,walkRun]
  | succ n ih =>
    by_cases ha:x∈A
    · constructor
      · intro _; exact ⟨0,by omega,ha,by omega⟩
      · intro _; simp [hitBefore,ha]
    · by_cases hb:x∈B
      · constructor
        · simp [hitBefore,ha,hb]
        · rintro ⟨j,hj,hA,hB⟩
          cases j with
          | zero => exact False.elim (ha hA)
          | succ j => exact False.elim (hB 0 (by omega) hb)
      · rw [hitBefore,if_neg ha,if_neg hb,mem_setOf_eq,ih]
        constructor
        · rintro ⟨j,hj,hA,hB⟩
          refine ⟨j+1,by omega,hA,?_⟩
          intro i hi
          cases i with
          | zero => exact hb
          | succ i => exact hB i (by omega)
        · rintro ⟨j,hj,hA,hB⟩
          cases j with
          | zero => exact False.elim (ha hA)
          | succ j => exact ⟨j,by omega,hA,fun i hi=>hB (i+1) (by omega)⟩

theorem eventualHitBefore_path (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (x : Address) (w : ℕ→WalkerSeed b) :
    w∈eventualHitBefore b W c A B x ↔ ∃ j,walkRun b W c j x w∈A ∧
      ∀ i<j,walkRun b W c i x w∉B := by
  simp only [eventualHitBefore,mem_iUnion,hitBefore_path]
  constructor
  · rintro ⟨n,j,_,hA,hB⟩; exact ⟨j,hA,hB⟩
  · rintro ⟨j,hA,hB⟩; exact ⟨j,j,le_rfl,hA,hB⟩

theorem eventualHitBefore_measurable (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    (x : Address) : MeasurableSet (eventualHitBefore b W c A B x) :=
  MeasurableSet.iUnion (fun n=>hitBefore_measurable _ _ _ _ _ n _)

theorem eventualHitBeforeProb_success (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    {x : Address} (hx:x∈A) : eventualHitBeforeProb b W c A B x=1 := by
  have he : eventualHitBefore b W c A B x=univ := by
    ext w; rw [eventualHitBefore_path]
    exact ⟨fun _=>mem_univ _,fun _=>⟨0,hx,by omega⟩⟩
  simp [eventualHitBeforeProb,he]

theorem eventualHitBeforeProb_failure (b : ℕ) (W : Set Address) (c : WalkConvention) (A B : Set Address)
    {x : Address} (hx:x∈B) (hn:x∉A) : eventualHitBeforeProb b W c A B x=0 := by
  have he : eventualHitBefore b W c A B x=∅ := by
    ext w; rw [eventualHitBefore_path]
    constructor
    · rintro ⟨j,hA,hB⟩
      cases j with
      | zero => exact False.elim (hn hA)
      | succ j => exact False.elim (hB 0 (by omega) hx)
    · exact False.elim
  simp [eventualHitBeforeProb,he]

#print axioms walkRun_add
#print axioms eventualHitBefore_path
end PushyBethe
