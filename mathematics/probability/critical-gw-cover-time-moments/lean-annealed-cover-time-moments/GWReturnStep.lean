import GWActualEntropy

open scoped BigOperators ENNReal
open Finset SimpleGraph GWFringe MeasureTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem return_hit_root_le_fresh_cover (adj : V→V→Bool) (root : V) (n : ℕ)
    (x : V) (S : Finset V) (hS : root∉S) :
    tail adj (some root) n (x,Finset.univ) ≤ tail adj none n (x,S) := by
  have hn : ¬reached (none:Option V) (x,S) := by
    intro h
    have hh : S=Finset.univ := h.1
    exact hS (hh.symm ▸ Finset.mem_univ root)
  induction n generalizing x S with
  | zero =>
    rw [tail_zero,tail_zero,if_neg hn]
    split <;> norm_num
  | succ n ih =>
    rw [tail_succ,tail_succ,if_neg hn]
    split
    · exact Finset.sum_nonneg fun y _=>mul_nonneg (walkProb_nonneg _ _ _) (tail_nonneg _ _ _ _)
    · refine Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_left ?_ (walkProb_nonneg _ _ _)
      by_cases hy : y=root
      · subst y
        have hR : reached (some root) (visit (x,Finset.univ) root) := by simp [reached,visit]
        rw [tail_eq_zero_of_reached adj _ hR]
        exact tail_nonneg _ _ _ _
      · have hx : root∉insert y S := by simp [hS,Ne.symm hy]
        have he : visit (x,Finset.univ) y=(y,Finset.univ) := by simp [visit]
        rw [he]
        exact ih y (insert y S) hx (by
          intro h; have hh : insert y S=Finset.univ := h.1; exact hx (hh.symm ▸ Finset.mem_univ root))

theorem hit_root_full_visited_le_fresh_cover (adj : V→V→Bool) (root : V) (n : ℕ) (x : V) :
    tail adj (some root) n (x,Finset.univ)≤tail adj none n (x,{x}) := by
  by_cases h : x=root
  · subst x
    have hR : reached (some root) ((root,Finset.univ):WalkState V) := by simp [reached]
    rw [tail_eq_zero_of_reached adj _ hR]
    exact tail_nonneg _ _ _ _
  · exact return_hit_root_le_fresh_cover adj root n x {x} (by simpa using Ne.symm h)

theorem return_after_first_block (adj : V→V→Bool) (root : V)
    (hd : ∀ x,degree adj x≠0) (n : ℕ) (c : ℝ)
    (hc : ∀ x, tail adj none n (x,{x})≤c) (m : ℕ) (z : WalkState V) :
    tail adj (some root) (m+n) z≤tail adj none m z+c := by
  induction m generalizing z with
  | zero =>
    rw [zero_add]
    by_cases h : reached (none:Option V) z
    · have hZ : z=(z.1,Finset.univ) := Prod.ext rfl h.1
      exact ((by rw [hZ]; exact (hit_root_full_visited_le_fresh_cover adj root n z.1).trans (hc z.1)) :
        tail adj (some root) n z≤c).trans (by have := tail_nonneg adj none 0 z; linarith)
    · have ha := tail_antitone_time adj (some root) hd z (Nat.zero_le n)
      have hb : 0≤c := (tail_nonneg adj none n (z.1,{z.1})).trans (hc z.1)
      rw [tail_zero,if_neg h]
      exact ha.trans (by change tail adj (some root) 0 z≤_; rw [tail_zero]; split <;> linarith)
  | succ m ih =>
    by_cases h : reached (none:Option V) z
    · have hZ : z=(z.1,Finset.univ) := Prod.ext rfl h.1
      have hl : tail adj (some root) n z≤c := by
        rw [hZ]
        exact (hit_root_full_visited_le_fresh_cover adj root n z.1).trans (hc z.1)
      exact ((tail_antitone_time adj (some root) hd z (show n≤m+1+n by omega)).trans hl).trans
        (by have := tail_nonneg adj none (m+1) z; linarith)
    · rw [show m+1+n=(m+n)+1 by omega,tail_succ,tail_succ,if_neg h]
      have ht : ¬reached (some root) z := fun hz=>h ⟨hz.1,fun r hr=>by simp at hr⟩
      rw [if_neg ht]
      calc
        _ ≤ ∑ y,walkProb adj z.1 y*(tail adj none m (visit z y)+c) := by
          exact Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_left (ih _) (walkProb_nonneg _ _ _)
        _ = _ := by simp_rw [mul_add]; rw [Finset.sum_add_distrib,←Finset.sum_mul,sum_walkProb adj z.1 (hd z.1),one_mul]

theorem one_block_cover_quarter (adj : V→V→Bool) (hd : ∀ x,degree adj x≠0)
    (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj none j (x,{x})≤M)
    (hlarge : 4*M≤k) : ∀ x,tail adj none k (x,{x})≤(1/4:ℝ) := by
  intro x
  have hh : (k:ℝ)*tail adj none k (x,{x})≤M := calc
    _ = ∑ j∈Finset.range k,tail adj none k (x,{x}) := by simp [nsmul_eq_mul]
    _ ≤ ∑ j∈Finset.range k,tail adj none j (x,{x}) :=
      Finset.sum_le_sum fun j hj=> tail_antitone_time adj none hd (x,{x}) (Finset.mem_range.mp hj).le
    _ ≤ _ := hM x
  exact le_of_mul_le_mul_right (by linarith [hh, hlarge] :
    tail adj none k (x,{x})*k≤(1/4 : ℝ)*k) (by exact_mod_cast hk)

theorem doubled_block_completion (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj none j (x,{x})≤M)
    (hlarge : 4*M≤k) :
    ∀ x,tail adj r (2*k) (x,{x})≤(1/2:ℝ) := by
  have hq := one_block_cover_quarter adj hd k hk M hM hlarge
  intro x
  cases r with
  | none =>
    exact (tail_antitone_time adj none hd _ (by omega)).trans ((hq x).trans (by norm_num))
  | some root =>
    rw [two_mul]
    exact (return_after_first_block adj root hd k (1/4) hq k (x,{x})).trans (by linarith [hq x])

#print axioms doubled_block_completion
end GWCover
