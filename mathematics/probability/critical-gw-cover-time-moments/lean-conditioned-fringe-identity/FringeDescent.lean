import FringeQueue

namespace GWFringe

theorem prefixQueue_succ (x : ℕ → ℕ) (k : ℕ) :
    prefixQueue x (k+1) = prefixQueue x k + (x k : ℤ) - 1 := by
  unfold prefixQueue
  rw [Finset.sum_range_succ]
  ring

theorem prefixQueue_zero (x : ℕ → ℕ) : prefixQueue x 0 = 0 := by
  simp [prefixQueue]

def FirstBlock (x : ℕ → ℕ) (s m : ℕ) : Prop :=
  0 < m ∧ prefixQueue x (s+m) = prefixQueue x s - 1 ∧
    ∀ j < m, prefixQueue x s ≤ prefixQueue x (s+j)

/-- Every vertex start in the good queue word has precisely one first
descent without wrapping, ending at or before the terminal edge. -/
theorem nonwrapping_firstBlock {x : ℕ → ℕ} {n s : ℕ}
    (htot : prefixQueue x n = -1)
    (hgood : ∀ t < n, 0 ≤ prefixQueue x t)
    (hs : s < n) :
    ∃! m, m ≤ n-s ∧ FirstBlock x s m := by
  let C (m : ℕ) := prefixQueue x (s+m) < prefixQueue x s
  have ht : C (n-s) := by
    change prefixQueue x (s+(n-s)) < prefixQueue x s
    rw [show s+(n-s)=n by omega, htot]
    have := hgood s hs
    omega
  have hex : ∃ m, C m := ⟨n-s, ht⟩
  let m := Nat.find hex
  have hm : C m := Nat.find_spec hex
  have hbound : m ≤ n-s := Nat.find_min' hex ht
  have hpos : 0 < m := by
    by_contra! hh
    have he : m = 0 := by omega
    simpa [C, he] using hm
  have hprev (j : ℕ) (hj : j < m) : prefixQueue x s ≤ prefixQueue x (s+j) := by
    exact le_of_not_gt (Nat.find_min hex hj)
  have hend : prefixQueue x (s+m) = prefixQueue x s - 1 := by
    have H := hprev (m-1) (by omega)
    have E := prefixQueue_succ x (s+(m-1))
    rw [show s+(m-1)+1=s+m by omega] at E
    have hk : 0 ≤ (x (s+(m-1)) : ℤ) := by positivity
    change prefixQueue x (s+m) < prefixQueue x s at hm
    omega
  refine ⟨m, ⟨hbound, hpos, hend, hprev⟩, ?_⟩
  rintro k ⟨hk, kp, ke, hp⟩
  have hkm : m ≤ k := Nat.find_min' hex (show C k by unfold C; omega)
  by_contra! h
  have H := hp m (by omega)
  omega

theorem remainder_total {x : ℕ → ℕ} {n m : ℕ}
    (hn : prefixQueue x n = -1) (hm : FirstBlock x 0 m) :
    prefixQueue x n - prefixQueue x m = 0 := by
  obtain ⟨_, he, _⟩ := hm
  rw [prefixQueue_zero, zero_add] at he
  omega

#print axioms nonwrapping_firstBlock
#print axioms remainder_total
end GWFringe
