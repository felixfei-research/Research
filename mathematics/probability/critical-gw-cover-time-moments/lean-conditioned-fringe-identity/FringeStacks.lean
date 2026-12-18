import FringeAggregate

namespace GWFringe

/-- Each pending slot records its parent; leftmost slots are visited first. -/
def depthStep (i degree : ℕ) (slots : List (Option ℕ)) : List (Option ℕ) :=
  match slots with
  | [] => []
  | _ :: tail => List.replicate degree (some i) ++ tail

def depthRun (x : ℕ → ℕ) (s : ℕ) : ℕ → List (Option ℕ) → List (Option ℕ)
  | 0, slots => slots
  | k+1, slots => depthStep (s+k) (x (s+k)) (depthRun x s k slots)

theorem depthRun_length {x : ℕ → ℕ} {s m : ℕ} {slots : List (Option ℕ)}
    (h : ∀ j < m, 0 < (slots.length : ℤ) +
      prefixQueue x (s+j) - prefixQueue x s) :
    ((depthRun x s m slots).length : ℤ) =
      (slots.length : ℤ) + prefixQueue x (s+m) - prefixQueue x s := by
  induction m with
  | zero => simp [depthRun]
  | succ m ih =>
    have H := ih (fun j hj => h j (by omega))
    have hp := h m (by omega)
    have he : depthRun x s m slots ≠ [] := by
      intro hz
      rw [hz] at H
      simp only [List.length_nil, Nat.cast_zero] at H
      omega
    cases hw : depthRun x s m slots with
    | nil => contradiction
    | cons a as =>
      rw [hw] at H
      rw [depthRun, hw, depthStep, List.length_append, List.length_replicate,
        show s+(m+1)=s+m+1 by omega, prefixQueue_succ]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at *
      omega

theorem firstBlock_stack_empty {x : ℕ → ℕ} {s m : ℕ} {parent : Option ℕ}
    (hm : FirstBlock x s m) :
    depthRun x s m [parent] = [] ∧
      ∀ j < m, depthRun x s j [parent] ≠ [] := by
  have hp (j : ℕ) (hj : j < m) :
      0 < ([parent].length : ℤ) + prefixQueue x (s+j) - prefixQueue x s := by
    have H := hm.2.2 j hj
    simp
    omega
  constructor
  · have H := depthRun_length hp
    have E := hm.2.1
    simp only [List.length_cons, List.length_nil, Nat.cast_one] at H
    apply List.length_eq_zero_iff.mp
    omega
  · intro j hj hz
    have H := depthRun_length (s := s) (m := j) (fun i hi => hp i (lt_trans hi hj))
    have P := hp j hj
    rw [hz] at H
    simp at H P
    omega

theorem depthRun_before_context {x : ℕ → ℕ} {s m : ℕ} {a b : List (Option ℕ)}
    (h : ∀ j < m, depthRun x s j a ≠ []) :
    depthRun x s m (a++b) = depthRun x s m a ++ b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := h m (by omega)
    rw [depthRun, depthRun, ih (fun j hj => h j (by omega))]
    cases hw : depthRun x s m a with
    | nil => contradiction
    | cons c d => simp [depthStep, List.append_assoc]

/-- Exploring a first-descent block visits precisely the descendants
of its initial pending slot, before touching any later slots. -/
theorem firstBlock_preserves_waiting_slots {x : ℕ → ℕ} {s m : ℕ} (hm : FirstBlock x s m)
    (parent : Option ℕ) (waiting : List (Option ℕ)) :
    depthRun x s m (parent :: waiting) = waiting ∧
      ∀ j < m, ∃ current : List (Option ℕ), current ≠ [] ∧
        depthRun x s j (parent :: waiting) = current ++ waiting := by
  obtain ⟨hempty,hactive⟩ := firstBlock_stack_empty (parent := parent) hm
  constructor
  · simpa [hempty] using depthRun_before_context (a := [parent]) (b := waiting) hactive
  · intro j hj
    refine ⟨depthRun x s j [parent], hactive j hj, ?_⟩
    exact depthRun_before_context (fun i hi => hactive i (lt_trans hi hj))

#print axioms firstBlock_preserves_waiting_slots
end GWFringe

namespace GWFringe

theorem firstBlock_at_rotated_head {n : ℕ} {x : Fin (n+1) → ℕ}
    (s : Fin (n+1)) {m : ℕ} (hm : m ≤ n+1-s.val) :
    FirstBlock (finWord (rotate x s)) 0 m ↔ FirstBlock (finWord x) s.val m := by
  have H (k : ℕ) (hk : k ≤ m) :
      prefixQueue (finWord (rotate x s)) k =
      prefixQueue (finWord x) (s.val+k) - prefixQueue (finWord x) s.val := by
    rw [prefix_rotate, circularPartial]
    split
    · rfl
    · have h : s.val+k=n+1 := by omega
      have hz : s.val+k-(n+1)=0 := by omega
      have h' := congrArg (prefixQueue (finWord x)) h
      rw [hz, prefixQueue_zero, add_zero, h']
  unfold FirstBlock
  simp only [zero_add, prefixQueue_zero, zero_sub]
  rw [H m le_rfl]
  constructor
  · rintro ⟨hm', he, ha⟩
    refine ⟨hm', by omega, ?_⟩
    intro j hj
    have E := ha j hj
    rw [H j hj.le] at E
    omega
  · rintro ⟨hm', he, ha⟩
    refine ⟨hm', by omega, ?_⟩
    intro j hj
    have E := ha j hj
    rw [H j hj.le]
    omega

theorem actual_preorder_vertex_fringe {n : ℕ} {x : Fin (n+1) → ℕ}
    (hx : Total x) (hg : GoodWord x) (s : Fin (n+1)) :
    ∃! m, m ≤ n+1-s.val ∧ FirstBlock (finWord (rotate x s)) 0 m ∧
      ∀ parent waiting, depthRun (finWord x) s.val m (parent :: waiting) = waiting ∧
        ∀ j < m, ∃ current : List (Option ℕ), current ≠ [] ∧
          depthRun (finWord x) s.val j (parent :: waiting) = current ++ waiting := by
  obtain ⟨m, ⟨hb,hf⟩,hu⟩ := nonwrapping_firstBlock hx hg s.isLt
  refine ⟨m, ⟨hb, (firstBlock_at_rotated_head s hb).mpr hf,
    firstBlock_preserves_waiting_slots hf⟩, ?_⟩
  intro k hk
  exact hu k ⟨hk.1, (firstBlock_at_rotated_head s hk.1).mp hk.2.1⟩

#print axioms actual_preorder_vertex_fringe
end GWFringe
