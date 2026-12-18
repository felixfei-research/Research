import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
namespace SpanRanking

def intervalUnion (a b : ℕ→ℝ) : Set ℝ := ⋃ i,Ioo (a i) (b i)

def forwardCross (U : Set ℝ) (e : ℝ) := {h | h∈U ∧ ∃ s∈Icc h (min 1 (h+e)),s∉U}

def intervalTail (a b e : ℝ) := Ioo a b ∩ Ici (b-e)

theorem union_outside_right {a b : ℕ→ℝ}
    (hab : ∀ i,a i<b i)
    (hpair : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) (i : ℕ) :
    b i ∉ intervalUnion a b := by
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  have hiNe : i≠j := fun h=> (lt_irrefl _) (h.symm ▸ hj.2)
  let z := (max (a i) (a j)+b i)/2
  have hZ1 : max (a i) (a j)<z := by
    dsimp [z]
    linarith [max_lt (hab i) hj.1]
  have hZ2 : z<b i := by dsimp [z]; linarith [max_lt (hab i) hj.1]
  exact Set.disjoint_left.mp (hpair hiNe)
    ⟨(le_max_left _ _).trans_lt hZ1,hZ2⟩
    ⟨(le_max_right _ _).trans_lt hZ1,hZ2.trans hj.2⟩

theorem crossing_eq_tails {a b : ℕ→ℝ}
    (hab : ∀ i,a i<b i) (hb : ∀ i,b i≤1)
    (hpair : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) (e : ℝ) :
    forwardCross (intervalUnion a b) e = ⋃ i,intervalTail (a i) (b i) e := by
  ext h
  constructor
  · rintro ⟨hu,s,hs,hout⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    have hbs : b i≤s := by
      by_contra hlt
      exact hout (mem_iUnion.mpr ⟨i,hi.1.trans_le hs.1,lt_of_not_ge hlt⟩)
    exact mem_iUnion.mpr ⟨i,hi,(sub_le_iff_le_add.mpr (by linarith [hbs,hs.2.trans (min_le_right _ _)]) : b i-e≤h)⟩
  · intro ht
    obtain ⟨i,hi,hEnd⟩ := mem_iUnion.mp ht
    refine ⟨mem_iUnion.mpr ⟨i,hi⟩,b i,⟨hi.2.le,le_min (hb i) (by have hh : b i-e≤h := hEnd; linarith)⟩,?_⟩
    exact union_outside_right hab hpair i

theorem interval_tail_volume {a b e : ℝ} (hab : a≤b) (he : 0≤e) :
    volume (intervalTail a b e) = ENNReal.ofReal (min (b-a) e) := by
  have hin : Ioo (max a (b-e)) b ⊆ intervalTail a b e := by
    intro x hx
    exact ⟨⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩,(le_max_right _ _).trans hx.1.le⟩
  have hout : intervalTail a b e ⊆ Icc (max a (b-e)) b := by
    intro x hx
    exact ⟨max_le hx.1.1.le hx.2,hx.1.2.le⟩
  have h1 := measure_mono (μ:=volume) hin
  have h2 := measure_mono (μ:=volume) hout
  rw [Real.volume_Ioo] at h1
  rw [Real.volume_Icc] at h2
  have hmin : b-max a (b-e)=min (b-a) e := by
    rcases le_total a (b-e) with h|h
    · rw [max_eq_right h,min_eq_right (by linarith)]; ring
    · rw [max_eq_left h,min_eq_left (by linarith)]
  rw [hmin] at h1 h2
  exact le_antisymm h2 h1

theorem actual_window_length_curve {a b : ℕ→ℝ}
    (hab : ∀ i,a i<b i) (hb : ∀ i,b i≤1)
    (hpair : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) {e : ℝ} (he : 0≤e) :
    volume (forwardCross (intervalUnion a b) e) = ∑' i,ENNReal.ofReal (min (b i-a i) e) := by
  rw [crossing_eq_tails hab hb hpair,measure_iUnion]
  · exact tsum_congr (fun i=>interval_tail_volume (hab i).le he)
  · intro i j hij
    exact (hpair hij).mono inter_subset_left inter_subset_left
  · intro i
    exact measurableSet_Ioo.inter measurableSet_Ici

/-- If the component touching 1 includes that endpoint in the relative topology,
it makes no contribution to forward exits. Its lost truncated length is at most e. -/
theorem relative_right_endpoint {a b : ℕ→ℝ}
    (hab : ∀ i,a i<b i) (hb : ∀ i,b i≤1)
    (hpair : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (e : ℝ) :
    forwardCross (intervalUnion a b ∪ {1}) e =
      ⋃ i : ℕ, ⋃ _ : b i<1, intervalTail (a i) (b i) e := by
  ext h
  constructor
  · rintro ⟨hh,s,hs,hout⟩
    have hu : h∈intervalUnion a b := by
      rcases hh with hU|h1
      · exact hU
      · have h1' : h=1 := h1
        have hss : s=1 := le_antisymm (hs.2.trans (min_le_left _ _)) (h1' ▸ hs.1)
        exact False.elim (hout (Or.inr hss))
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    have hbs : b i≤s := by
      by_contra hlt
      exact hout (Or.inl (mem_iUnion.mpr ⟨i,hi.1.trans_le hs.1,lt_of_not_ge hlt⟩))
    have hbi : b i<1 := by
      by_contra h'
      have hb' : 1≤b i := le_of_not_gt h'
      exact hout (Or.inr (le_antisymm (hs.2.trans (min_le_left _ _)) (hb'.trans hbs)))
    have hh' : b i-e≤h := by linarith [hbs,hs.2.trans (min_le_right _ _)]
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hbi,hi,hh'⟩⟩
  · intro ht
    obtain ⟨i,hh⟩ := mem_iUnion.mp ht
    obtain ⟨hbi,hi,hEnd⟩ := mem_iUnion.mp hh
    have hEnd' : b i-e≤h := hEnd
    refine ⟨Or.inl (mem_iUnion.mpr ⟨i,hi⟩), b i,
      ⟨hi.2.le,le_min hbi.le (by linarith)⟩,?_⟩
    exact fun H=>H.elim (union_outside_right hab hpair i) hbi.ne

theorem terminal_loss_at_most {a b e : ℝ} (he : 0≤e) :
    volume (intervalTail a b e)≤ENNReal.ofReal e := by
  apply (measure_mono (μ:=volume) (show intervalTail a b e ⊆ Icc (b-e) b from
    fun x hx=>⟨hx.2,hx.1.2.le⟩)).trans
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  linarith

end SpanRanking
