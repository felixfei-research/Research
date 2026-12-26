import RubinsteinDukeRayleighSpectrum
import Mathlib.Data.Fin.SuccPred

open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- At a positive maximum where the actual generator is nonnegative,
every active exchange preserves the maximum, and the maximum cannot
carry a mark at the left killing end. An occupied unmarked left end can
be deleted without changing the maximum. -/
theorem actual_peak_left_moves (n k : ℕ) (d M : ℝ) (hd : 0 ≤ d) (hM : 0 < M)
    (f : ValidMarks (Fin (n+1)) k → ℝ) (hf : ∀ q, f q ≤ M)
    (p : ValidMarks (Fin (n+1)) k) (hp : f p = M)
    (hL : 0 ≤ validMarkedGenerator n k d f p) :
    (∀ i : Fin n, activeEdge i.castSucc i.succ p.val.1 →
       f (edgeMarkEquiv i.castSucc i.succ p) = M) ∧
    0 ∉ p.val.2 ∧ (0 ∈ p.val.1 → f (endMarkEquiv 0 p) = M) := by
  let E : Fin n → ℝ := fun i => markedEdge i.castSucc i.succ (extendValid f) p.val.1 p.val.2
  let B : Fin (n+1) → ℝ := fun i => markedEnd d i (extendValid f) p.val.1 p.val.2
  have hE (i : Fin n) : E i ≤ 0 := by
    change markedEdge i.castSucc i.succ (extendValid f) p.val.1 p.val.2 ≤ 0
    rw [actual_edge_on_valid]
    unfold jumpTerm
    rw [hp]
    apply mul_nonpos_of_nonneg_of_nonpos
    · unfold edgeRate
      split_ifs <;> norm_num
    · exact sub_nonpos.mpr (hf _)
  have hB (i : Fin (n+1)) : B i ≤ 0 := by
    change markedEnd d i (extendValid f) p.val.1 p.val.2 ≤ 0
    rw [actual_end_on_valid]
    unfold jumpTerm
    rw [hp]
    have hrate : 0 ≤ endRate d i p := by
      unfold endRate
      split_ifs <;> norm_num [hd]
    have hkill : 0 ≤ endKill i p := by
      unfold endKill
      split_ifs <;> norm_num
    exact sub_nonpos_of_le (le_trans (mul_nonpos_of_nonneg_of_nonpos hrate
      (sub_nonpos.mpr (hf _))) (mul_nonneg hkill hM.le))
  have hsum : (∑ i, E i) ≤ 0 := Finset.sum_nonpos (fun i _ => hE i)
  have hLg : 0 ≤ (∑ i, E i) + B 0 + B (Fin.last n) := hL
  have hzeroE (i : Fin n) : E i = 0 := by
    have hh := (Finset.univ : Finset (Fin n)).sum_erase_add E (mem_univ i)
    have hrest : (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, E j) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => hE j)
    linarith [hE i, hB 0, hB (Fin.last n)]
  have hzB : B 0 = 0 := by linarith [hB 0,hB (Fin.last n)]
  constructor
  · intro i hi
    have he := hzeroE i
    change markedEdge i.castSucc i.succ (extendValid f) p.val.1 p.val.2 = 0 at he
    rw [actual_edge_on_valid] at he
    simp [jumpTerm,edgeRate,hi,hp] at he
    exact sub_eq_zero.mp he
  · have he : markedEnd d 0 (extendValid f) p.val.1 p.val.2 = 0 := hzB
    rw [actual_end_on_valid] at he
    have hm : 0 ∉ p.val.2 := by
      intro h
      simp [jumpTerm,endRate,endKill,h,hp] at he
      linarith
    refine ⟨hm, ?_⟩
    intro ho
    simp [jumpTerm,endRate,endKill,hm,ho,hp] at he
    exact sub_eq_zero.mp he

def occupancyHeight {n k : ℕ} (p : ValidMarks (Fin (n+1)) k) : ℕ :=
  ∑ r ∈ p.val.1, (r.val + 1)

theorem occupancyHeight_left_delete {n k : ℕ} (p : ValidMarks (Fin (n+1)) k)
    (hj : 0 ∉ p.val.2) (hs : 0 ∈ p.val.1) :
    occupancyHeight (endMarkEquiv 0 p) < occupancyHeight p := by
  change occupancyHeight (endToggle 0 p) < _
  simp [occupancyHeight,endToggle,hj,hs,← (p.val.1).sum_erase_add (fun r => r.val+1) hs]

theorem occupancyHeight_left_swap {n k : ℕ} (p : ValidMarks (Fin (n+1)) k)
    (i : Fin n) (hs : i.succ ∈ p.val.1) (hv : i.castSucc ∉ p.val.1) :
    occupancyHeight (edgeMarkEquiv i.castSucc i.succ p) < occupancyHeight p := by
  let S := p.val.1
  let l := i.castSucc
  let r := i.succ
  change (∑ z ∈ S.map (Equiv.swap l r).toEmbedding, (z.val + 1)) < ∑ z ∈ S, (z.val + 1)
  rw [Finset.sum_map]
  have hh : (∑ z ∈ S.erase r, ((Equiv.swap l r z).val + 1)) =
      ∑ z ∈ S.erase r, (z.val + 1) := by
    apply Finset.sum_congr rfl
    intro z hz
    have hzr := (mem_erase.mp hz).1
    have hzl : z ≠ l := fun he => hv (by simpa [he,l,S] using (mem_erase.mp hz).2)
    rw [Equiv.swap_apply_of_ne_of_ne hzl hzr]
  have hx := S.sum_erase_add (fun z => (Equiv.swap l r z).val + 1) hs
  have hy := S.sum_erase_add (fun z => z.val + 1) hs
  change (∑ z ∈ S.erase r, ((Equiv.swap l r z).val+1)) + ((Equiv.swap l r r).val+1) =
    ∑ z ∈ S, ((Equiv.swap l r z).val+1) at hx
  rw [hh, Equiv.swap_apply_right] at hx
  change (∑ z ∈ S, ((Equiv.swap l r z).val+1)) < ∑ z ∈ S, (z.val+1)
  rw [← hx, ← hy]
  change (∑ z ∈ S.erase r, (z.val+1)) + (i.val+1) <
    (∑ z ∈ S.erase r, (z.val+1)) + (i.val+1+1)
  omega

/-- The leftmost occupied particle gives a strictly decreasing removal or
leftward-swap path. No positive peak of a nonpositive-eigenvalue
eigenfunction can be trapped in a nonempty marked state. -/
theorem actual_peak_descent (n k : ℕ) (d M : ℝ) (hd : 0 ≤ d) (hM : 0 < M)
    (f : ValidMarks (Fin (n+1)) k → ℝ) (hf : ∀ q, f q ≤ M)
    (p : ValidMarks (Fin (n+1)) k) (hp : f p = M)
    (hL : 0 ≤ validMarkedGenerator n k d f p) (hs : p.val.1.Nonempty) :
    ∃ q, f q = M ∧ occupancyHeight q < occupancyHeight p := by
  obtain ⟨hMove,hKill,hDelete⟩ := actual_peak_left_moves n k d M hd hM f hf p hp hL
  let r := p.val.1.min' hs
  have hr : r ∈ p.val.1 := min'_mem _ _
  by_cases h0 : r = 0
  · have hocc : 0 ∈ p.val.1 := h0 ▸ hr
    exact ⟨endMarkEquiv 0 p, hDelete hocc, occupancyHeight_left_delete p hKill hocc⟩
  · obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero h0
    have hocc : i.succ ∈ p.val.1 := hi.symm ▸ hr
    have hv : i.castSucc ∉ p.val.1 := by
      intro he
      have hmin : r ≤ i.castSucc := min'_le p.val.1 _ he
      rw [← hi] at hmin
      exact (not_le_of_gt i.castSucc_lt_succ) hmin
    exact ⟨edgeMarkEquiv i.castSucc i.succ p,
      hMove i (Or.inr ⟨hv,hocc⟩),occupancyHeight_left_swap p i hocc hv⟩

theorem actual_peak_at_empty_exists (n k : ℕ) (d M : ℝ) (hd : 0 ≤ d) (hM : 0 < M)
    (f : ValidMarks (Fin (n+1)) k → ℝ) (hf : ∀ q, f q ≤ M)
    (hn : ∃ p, f p = M)
    (hL : ∀ p, f p = M → 0 ≤ validMarkedGenerator n k d f p) :
    ∃ p, f p = M ∧ p.val.1 = ∅ := by
  classical
  let S := Finset.univ.filter (fun p : ValidMarks (Fin (n+1)) k => f p = M)
  have hS : S.Nonempty := by obtain ⟨p,hp⟩ := hn;exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image S occupancyHeight hS
  have hpeak := (mem_filter.mp hp).2
  refine ⟨p,hpeak,?_⟩
  by_contra hne
  obtain ⟨q,hq,hlow⟩ := actual_peak_descent n k d M hd hM f hf p hpeak (hL p hpeak)
    (Finset.nonempty_iff_ne_empty.mpr hne)
  exact (not_lt_of_ge (hmin q (mem_filter.mpr ⟨mem_univ _,hq⟩))) hlow

theorem actual_positive_mark_degree_eigenvalues_strictly_positive
    (n k : ℕ) (hk : 0 < k) (d b : ℝ) (hd : 0 ≤ d)
    (he : ValidMarkedEigenvalue n k d b) : 0 < b := by
  classical
  by_contra! hb
  obtain ⟨v,hv,hEig⟩ := he
  have hn : ∃ p, v p ≠ 0 := by by_contra! h; exact hv (funext h)
  obtain ⟨p₀,hp₀⟩ := hn
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p => |v p|) (⟨p₀,mem_univ _⟩ : (Finset.univ : Finset (ValidMarks (Fin (n+1)) k)).Nonempty)
  let M := |v p|
  have hM : 0 < M := (abs_pos.mpr hp₀).trans_le (hmax p₀ (mem_univ _))
  let e : ℝ := if 0 ≤ v p then 1 else -1
  let f : ValidMarks (Fin (n+1)) k → ℝ := e • v
  have hf (q) : f q ≤ M := by
    have hq : |v q| ≤ M := hmax q (mem_univ _)
    have hh : f q ≤ |v q| := by
      change e * v q ≤ _
      unfold e
      split_ifs <;> simp [le_abs_self,neg_le_abs]
    exact hh.trans hq
  have hp : f p = M := by
    change e * v p = |v p|
    unfold e
    split_ifs with hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_neg (lt_of_not_ge hh)]
  have hLf (q) (hq : f q = M) : 0 ≤ validMarkedGenerator n k d f q := by
    change 0 ≤ validMarkedGenerator n k d (e • v) q
    rw [map_smul]
    change 0 ≤ e * validMarkedGenerator n k d v q
    rw [hEig q]
    have hh : e * v q = M := hq
    calc
      0 ≤ -b * M := mul_nonneg (neg_nonneg.mpr hb) hM.le
      _ = _ := by rw [← hh]; ring
  obtain ⟨q,_,hq⟩ := actual_peak_at_empty_exists n k d M hd hM f hf ⟨p,hp⟩ hLf
  have heJ : q.val.2 = ∅ := Finset.subset_empty.mp (hq ▸ q.property.1)
  have hc : q.val.2.card = k := q.property.2
  simp [heJ] at hc
  omega

end RubinsteinDuke

#print axioms RubinsteinDuke.actual_peak_left_moves
#print axioms RubinsteinDuke.actual_peak_descent
#print axioms RubinsteinDuke.actual_positive_mark_degree_eigenvalues_strictly_positive
