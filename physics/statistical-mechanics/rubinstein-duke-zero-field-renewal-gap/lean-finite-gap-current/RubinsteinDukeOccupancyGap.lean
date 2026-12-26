import RubinsteinDukeOccupationMonomials

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def siteBarrier (n : ℕ) (r : Fin (n+1)) : ℝ :=
  (n:ℝ)+2 + (r.val:ℝ)*((n:ℝ)-(r.val:ℝ))

theorem siteBarrier_pos (n : ℕ) (r : Fin (n+1)) : 0 < siteBarrier n r := by
  unfold siteBarrier
  have h : (r.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show r.val ≤ n by omega)
  have hr : 0 ≤ (r.val:ℝ) := by positivity
  have hn : 0 ≤ (n:ℝ) := by positivity
  nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]

theorem siteBarrier_upper (n : ℕ) (r : Fin (n+1)) :
    siteBarrier n r ≤ ((n:ℝ)+2)^2 := by
  unfold siteBarrier
  have h : (r.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show r.val ≤ n by omega)
  have hr : 0 ≤ (r.val:ℝ) := by positivity
  have hn : 0 ≤ (n:ℝ) := by positivity
  nlinarith [mul_nonneg hn (sub_nonneg.mpr h), sq_nonneg (r.val:ℝ)]

theorem barrier_swap_difference (n : ℕ) (i : Fin n) (r : Fin (n+1)) :
    siteBarrier n (Equiv.swap i.castSucc i.succ r) - siteBarrier n r =
      (if r = i.castSucc then (n:ℝ)-2*(r.val:ℝ)-1 else 0) +
      (if r = i.succ then -(n:ℝ)+2*(r.val:ℝ)-1 else 0) := by
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  by_cases hl : r = i.castSucc
  · subst r
    simp [Equiv.swap_apply_left,siteBarrier,hne,Fin.val_succ]
    ring
  · by_cases hr : r = i.succ
    · subst r
      simp [Equiv.swap_apply_right,siteBarrier,hne.symm,Fin.val_succ]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne hl hr]
      simp [hl,hr]

theorem sum_singleton_barrier_edges (n : ℕ) (r : Fin (n+1)) :
    (∑ i : Fin n, (siteBarrier n (Equiv.swap i.castSucc i.succ r) - siteBarrier n r)) =
      (if r.val < n then (n:ℝ)-2*(r.val:ℝ)-1 else 0) +
      (if 0 < r.val then -(n:ℝ)+2*(r.val:ℝ)-1 else 0) := by
  simp_rw [barrier_swap_difference]
  rw [Finset.sum_add_distrib]
  have h₁ : (∑ i : Fin n, if r = i.castSucc then (n:ℝ)-2*(r.val:ℝ)-1 else 0) =
      if r.val < n then (n:ℝ)-2*(r.val:ℝ)-1 else 0 := by
    split_ifs with h
    · let i : Fin n := ⟨r.val,h⟩
      have he : r = i.castSucc := Fin.ext rfl
      rw [Finset.sum_eq_single i,if_pos he]
      · intro j _ hji
        have hne : r ≠ j.castSucc := by
          intro hh
          apply hji
          exact Fin.ext (congrArg Fin.val hh).symm
        simp [hne]
      · simp
    · apply Finset.sum_eq_zero
      intro i _
      have hn : r ≠ i.castSucc := by
        intro he
        apply h
        exact (congrArg Fin.val he) ▸ i.isLt
      simp [hn]
  have h₂ : (∑ i : Fin n, if r = i.succ then -(n:ℝ)+2*(r.val:ℝ)-1 else 0) =
      if 0 < r.val then -(n:ℝ)+2*(r.val:ℝ)-1 else 0 := by
    split_ifs with h
    · let i : Fin n := ⟨r.val-1,by omega⟩
      have he : r = i.succ := Fin.ext (by simp [i]; omega)
      rw [Finset.sum_eq_single i,if_pos he]
      · intro j _ hji
        have hne : r ≠ j.succ := by
          intro hh
          apply hji
          apply Fin.ext
          have hj := congrArg Fin.val hh
          simp [i,Fin.val_succ] at hj ⊢
          omega
        simp [hne]
      · simp
    · apply Finset.sum_eq_zero
      intro i _
      have hn : r ≠ i.succ := by
        intro he
        apply h
        have hh := congrArg Fin.val he
        simp at hh
        omega
      simp [hn]
  rw [h₁,h₂]

theorem singleton_barrier_killed (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (r : Fin (n+1)) :
    (∑ i : Fin n, (siteBarrier n (Equiv.swap i.castSucc i.succ r) - siteBarrier n r)) +
      (if (0:Fin (n+1)) = r then -(2*d+1)*siteBarrier n r else 0) +
      (if Fin.last n = r then -(2*d+1)*siteBarrier n r else 0) ≤ -2 := by
  rw [sum_singleton_barrier_edges]
  have hb : 0 ≤ siteBarrier n r := (siteBarrier_pos n r).le
  have hdterm : 0 ≤ (2*d)*siteBarrier n r := mul_nonneg (by positivity) hb
  by_cases hl : r.val = 0
  · have he : (0:Fin (n+1)) = r := Fin.ext hl.symm
    by_cases hn : n=0
    · subst n
      have he' : Fin.last 0 = r := Fin.ext (by simp)
      simp [he,he',siteBarrier] at *
      linarith
    · have hlt : r.val < n := by omega
      have hne : Fin.last n ≠ r := by
        intro hh
        have hv := congrArg Fin.val hh
        simp [hl] at hv
        exact hn hv
      have hnn : 0 < n := by omega
      simp [hl,he,hn,hne,siteBarrier,hnn] at *
      nlinarith
  · by_cases hr : r.val = n
    · have he : Fin.last n = r := Fin.ext hr.symm
      have hne : (0:Fin (n+1)) ≠ r := fun hh => hl (congrArg Fin.val hh).symm
      have hp : 0 < r.val := by omega
      have hnn : 0 < n := by omega
      simp [hr,he,hne,siteBarrier,hnn] at *
      nlinarith
    · have hneL : (0:Fin (n+1)) ≠ r := fun hh => hl (congrArg Fin.val hh).symm
      have hneR : Fin.last n ≠ r := fun hh => hr (congrArg Fin.val hh).symm
      have hlt : r.val < n := by omega
      have hp : 0 < r.val := by omega
      simp [hlt,hp,hneL,hneR]
      ring_nf
      exact le_rfl

noncomputable def subsetBarrier (n : ℕ) (J : Finset (Fin (n+1))) : ℝ :=
  ∑ r ∈ J, siteBarrier n r

theorem subsetBarrier_pos (n : ℕ) (J : Finset (Fin (n+1))) (hJ : J.Nonempty) :
    0 < subsetBarrier n J :=
  Finset.sum_pos (fun r _ => siteBarrier_pos n r) hJ

theorem subsetBarrier_killed (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (J : Finset (Fin (n+1))) :
    centeredKilledSubsetGenerator n d (subsetBarrier n) J ≤
      -(2 / ((n:ℝ)+2)^2) * subsetBarrier n J := by
  have hEdge (i : Fin n) :
      subsetBarrier n (J.map (Equiv.swap i.castSucc i.succ).toEmbedding) - subsetBarrier n J =
      ∑ r ∈ J, (siteBarrier n (Equiv.swap i.castSucc i.succ r) - siteBarrier n r) := by
    unfold subsetBarrier
    rw [Finset.sum_map,← Finset.sum_sub_distrib]
    rfl
  have hEnd (i : Fin (n+1)) :
      (if i ∈ J then -(2*d+1)*subsetBarrier n J else 0) ≤
      ∑ r ∈ J, if i = r then -(2*d+1)*siteBarrier n r else 0 := by
    by_cases hi : i ∈ J
    · rw [if_pos hi,Finset.sum_eq_single i,if_pos rfl]
      · apply mul_le_mul_of_nonpos_left _ (by linarith)
        exact Finset.single_le_sum (fun r _ => (siteBarrier_pos n r).le) hi
      · intro r _ hr
        simp [Ne.symm hr]
      · simp [hi]
    · rw [if_neg hi]
      have he : (∑ r ∈ J, if i = r then -(2*d+1)*siteBarrier n r else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hne : i ≠ r := fun hh => hi (hh ▸ hr)
        simp [hne]
      rw [he]
  calc
    _ ≤ ∑ r ∈ J,
          ((∑ i : Fin n, (siteBarrier n (Equiv.swap i.castSucc i.succ r) - siteBarrier n r)) +
          (if (0:Fin (n+1)) = r then -(2*d+1)*siteBarrier n r else 0) +
          (if Fin.last n = r then -(2*d+1)*siteBarrier n r else 0)) := by
        unfold centeredKilledSubsetGenerator
        simp_rw [hEdge]
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
        exact add_le_add (add_le_add le_rfl (hEnd 0)) (hEnd (Fin.last n))
    _ ≤ ∑ r ∈ J, -(2 / ((n:ℝ)+2)^2) * siteBarrier n r := by
        apply Finset.sum_le_sum
        intro r _
        have h := singleton_barrier_killed n d hd r
        apply h.trans
        have hden : 0 < ((n:ℝ)+2)^2 := by positivity
        have hu := siteBarrier_upper n r
        have hh := (div_le_iff₀ hden).mpr (show 2 * siteBarrier n r ≤ 2 * ((n:ℝ)+2)^2 by linarith)
        rw [show -(2 / ((n:ℝ)+2)^2) * siteBarrier n r = -(2*siteBarrier n r / ((n:ℝ)+2)^2) by ring]
        linarith
    _ = _ := by rw [subsetBarrier,Finset.mul_sum]

end RubinsteinDuke

#print axioms RubinsteinDuke.siteBarrier_upper
#print axioms RubinsteinDuke.sum_singleton_barrier_edges
#print axioms RubinsteinDuke.singleton_barrier_killed
#print axioms RubinsteinDuke.subsetBarrier_killed
