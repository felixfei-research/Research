import FringeCycle

open scoped BigOperators
namespace GWFringe

def prefixQueue (x : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, ((x i : ℤ) - 1)

def circularPartial (x : ℕ → ℕ) (n s k : ℕ) : ℤ :=
  if s+k < n then prefixQueue x (s+k) - prefixQueue x s
  else prefixQueue x n - prefixQueue x s + prefixQueue x (s+k-n)

theorem goodStart_iff_nonnegativeCircular {x : ℕ → ℕ} {n s : ℕ}
    (htot : prefixQueue x n = -1) :
    GoodStart n (prefixQueue x) s ↔ s < n ∧ ∀ k < n, 0 ≤ circularPartial x n s k := by
  constructor
  · rintro ⟨hs, ha, hb⟩
    refine ⟨hs, ?_⟩
    intro k hk
    unfold circularPartial
    split
    · have H := ha (s+k) (by omega) (by assumption)
      omega
    · have H := hb (s+k-n) (by omega)
      omega
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_, ?_⟩
    · intro t hst ht
      have H := h (t-s) (by omega)
      have he : s+(t-s)=t := by omega
      rwa [circularPartial, he, if_pos ht, sub_nonneg] at H
    · intro t hts
      have H := h (n-s+t) (by omega)
      have he : s+(n-s+t)=n+t := by omega
      have hne : ¬n+t<n := by omega
      rw [circularPartial, he, if_neg hne, show n+t-n=t by omega, htot] at H
      omega

theorem queue_cycle_lemma {x : ℕ → ℕ} {n : ℕ}
    (hn : 0<n) (htot : prefixQueue x n = -1) :
    ∃! s, s < n ∧ ∀ k < n, 0 ≤ circularPartial x n s k := by
  simpa only [← goodStart_iff_nonnegativeCircular htot] using
    goodStart_exists_unique hn (prefixQueue x)

#print axioms queue_cycle_lemma
end GWFringe
