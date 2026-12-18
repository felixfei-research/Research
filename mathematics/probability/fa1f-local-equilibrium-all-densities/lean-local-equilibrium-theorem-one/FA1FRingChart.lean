import FA1FGapIteration
namespace FA1FLine

/-- On the padded line clock tape, a physical ring uses one period of
clock labels, and that site's cyclic refresh acts on every lift. -/
def cyclicChartRefresh (m l : ℤ) (a : Ring) (x : Layout) : Layout := fun j =>
  if l≤a.1 ∧ a.1<l+m ∧ (j-l)%m=(a.1-l)%m then
    if x (j-1) || x (j+1) then a.2 else x j
  else x j

def runCyclicChart (m l : ℤ) : List Ring→Layout→Layout
  | [],x => x
  | a::t,x => runCyclicChart m l t (cyclicChartRefresh m l a x)

private lemma cyclic_refresh_agree_chart (m l : ℤ) (a : Ring) (x y : Layout) (j : ℤ)
    (hlo : l≤j) (hhi : j<l+m) (H : ∀ k, mayMove a k j → x k=y k) :
    cyclicChartRefresh m l a x j = refresh a y j := by
  have Hj := H j (Or.inl rfl)
  by_cases E : j=a.1
  · subst j
    have Hm := H (a.1-1) (Or.inr ⟨rfl,Or.inl rfl⟩)
    have Hp := H (a.1+1) (Or.inr ⟨rfl,Or.inr rfl⟩)
    simp [cyclicChartRefresh,hlo,hhi,refresh,Hj,Hm,Hp]
  · have Hd : ¬(l≤a.1 ∧ a.1<l+m ∧ (j-l)%m=(a.1-l)%m) := by
      rintro ⟨hA,hB,hM⟩
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ j-l) (by omega : j-l<m),
          Int.emod_eq_of_lt (by omega : 0 ≤ a.1-l) (by omega : a.1-l<m)] at hM
      exact E (by omega)
    simp [cyclicChartRefresh,Hd,refresh,E,Hj]

private theorem cyclic_chart_disagreement_path (m l : ℤ) (t : List Ring)
    (W : Set ℤ) (x y : Layout) (j : ℤ) (HW : ∀ i∈W, l ≤ i ∧ i < l+m)
    (Hxy : ∀ i∈W,x i=y i) (H : runCyclicChart m l t x j≠run t y j) :
    ∃ i∉W, reaches t i j := by
  classical
  induction t generalizing W x y j with
  | nil => exact ⟨j,fun hj=>H (Hxy j hj),rfl⟩
  | cons a as ih =>
    let V : Set ℤ := {i | i∈W ∧ ∀ k, mayMove a k i → k∈W}
    have Vw : ∀ i∈V, l ≤ i ∧ i < l+m := fun i h=>HW i h.1
    have Ve : ∀ i∈V,cyclicChartRefresh m l a x i=refresh a y i := by
      intro i hi
      exact cyclic_refresh_agree_chart m l a x y i (HW i hi.1).1 (HW i hi.1).2
        (fun k h=>Hxy k (hi.2 k h))
    obtain ⟨i,hI,hR⟩ := ih V (cyclicChartRefresh m l a x) (refresh a y) j Vw Ve H
    by_cases hWi : i∈W
    · have D : ¬∀ k, mayMove a k i → k∈W := fun k=>hI ⟨hWi,k⟩
      push_neg at D
      obtain ⟨k,hk,hWk⟩ := D
      exact ⟨k,hWk,i,hk,hR⟩
    · exact ⟨i,hWi,i,Or.inl rfl,hR⟩

theorem cyclic_chart_disagreement_two_sweeps (m l : ℤ) (t : List Ring) (x y : Layout)
    (j : ℤ) (d : ℕ) (hlo : l≤j-(d:ℤ)+1) (hhi : j+(d:ℤ)≤l+m)
    (H : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i)
    (hne : runCyclicChart m l t x j≠run t y j) :
    (ascendingTo j d).Sublist (t.map Prod.fst) ∨
      (descendingTo j d).Sublist (t.map Prod.fst) := by
  let W : Set ℤ := {i | j-(d:ℤ) < i ∧ i < j+(d:ℤ)}
  obtain ⟨i,HI,HR⟩ := cyclic_chart_disagreement_path m l t W x y j
    (fun k hk=>⟨by have := hk.1; omega,by have := hk.2; omega⟩)
    (fun k hk=>H k hk.1 hk.2) hne
  obtain ⟨s,hs,hW⟩ := reaches_clock_subsequence t i j HR
  by_cases he : i≤j-(d:ℤ)
  · exact Or.inl ((crosses_contains_ascending s i j hW d he).trans hs)
  · have he' : j+(d:ℤ) ≤ i := by by_contra nh; exact HI ⟨by omega,by omega⟩
    exact Or.inr ((crosses_contains_descending s i j hW d he').trans hs)

#print axioms cyclic_chart_disagreement_two_sweeps
open scoped BigOperators
noncomputable section
variable {A : Type*} [Fintype A]
def cyclicMismatchIndicator (m origin : ℤ) (x y : Layout) (j : ℤ) (l : List Ring) : ℝ :=
  if runCyclicChart m origin l x j ≠ run l y j then 1 else 0

/-- Actual same-clock finite deterministic-size comparison at a site,
uniform in the size or location of the available finite refresh sites.
All clocks here are true physical line refreshes. -/
theorem actual_cyclic_line_shared_clock_finite_speed (site : A↪ℤ) [Nonempty A] {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (m origin : ℤ) (x y : Layout) (j : ℤ) (d : ℕ)
    (hlo : origin≤j-(d:ℤ)+1) (hhi : j+(d:ℤ)≤origin+m)
    (H : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i) :
    clockExpectation site q t (cyclicMismatchIndicator m origin x y j) ≤ 2*t^d/(d.factorial:ℝ) := by
  let F (l : List Ring) := (appearances (ascendingTo j d) (l.map Prod.fst):ℝ)
  let G (l : List Ring) := (appearances (descendingTo j d) (l.map Prod.fst):ℝ)
  obtain ⟨hF,HF⟩ := clock_appearing_sequence_bound_with_summability site hq hQ ht (ascendingTo j d)
  obtain ⟨hG,HG⟩ := clock_appearing_sequence_bound_with_summability site hq hQ ht (descendingTo j d)
  have hsum : Summable (poissonWordTerm site q t (fun l=>F l+G l)) := by
    rw [poissonWordTerm_add]
    exact hF.add hG
  have hN (l : List Ring) : 0≤cyclicMismatchIndicator m origin x y j l := by unfold cyclicMismatchIndicator; split <;> norm_num
  have HB (l : List Ring) : cyclicMismatchIndicator m origin x y j l≤F l+G l := by
    unfold cyclicMismatchIndicator
    split
    · rename_i E
      rcases cyclic_chart_disagreement_two_sweeps m origin l x y j d hlo hhi H E with h|h
      · exact (by dsimp [F]; exact_mod_cast (appearances_ge_one_of_sublist h) : 1≤F l).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · exact (by dsimp [G]; exact_mod_cast (appearances_ge_one_of_sublist h) : 1≤G l).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · positivity
  apply (clockExpectation_mono_of_summable site hq hQ ht hN HB hsum).trans
  rw [clockExpectation_add site q t hF hG]
  simp only [ascendingTo_length,descendingTo_length] at HF HG
  exact (add_le_add HF HG).trans_eq (by ring)


#print axioms actual_cyclic_line_shared_clock_finite_speed
end
end FA1FLine
