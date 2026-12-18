import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open Set
namespace BrownianWindows

theorem normalized_window (d start dur w : ℝ) (hd : 0 < d)
    (hs0 : 0 ≤ start) (hs1 : start ≤ d/8) (hD0 : 4*d ≤ dur) (hD1 : dur ≤ 5*d)
    (hw0 : d/2 ≤ w) (hw1 : w ≤ 9*d/8) :
    (w-start)/dur ∈ Icc (1/16:ℝ) (1/3:ℝ) := by
  have hD : 0 < dur := by linarith
  constructor
  · rw [le_div_iff₀ hD]
    linarith
  · rw [div_le_iff₀ hD]
    linarith

theorem excursion_window (X E : ℝ → ℝ) (r d s₀ u₀ start dur level : ℝ)
    (hr : 0 < r) (hd : d = r^2) (hs0 : 0 ≤ start) (hs1 : start ≤ d/8)
    (hD0 : 4*d < dur) (hD1 : dur ≤ 5*d) (hl : level ≤ u₀+2*r)
    (hmark : ∀ z ∈ Icc (1/16:ℝ) (1/3:ℝ), 2 < E z)
    (hshape : ∀ z, 0 ≤ z → z ≤ 1 →
      X (s₀+start+dur*z) = level - Real.sqrt dur * E z) :
    ∀ w ∈ Icc (d/2) (9*d/8), X (s₀+w) < u₀-2*r := by
  intro w hw
  have hd' : 0 < d := by rw [hd]; positivity
  have hD : 0 < dur := by linarith
  let z := (w-start)/dur
  have hz : z ∈ Icc (1/16:ℝ) (1/3:ℝ) :=
    normalized_window d start dur w hd' hs0 hs1 hD0.le hD1 hw.1 hw.2
  have htime : s₀+start+dur*z=s₀+w := by
    unfold z
    rw [← mul_div_assoc, mul_div_cancel_left₀ (w-start) (ne_of_gt hD)]
    ring
  have hsqrt : 2*r < Real.sqrt dur := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith [hD0,hd]
  have he := hmark z hz
  have hdpth : 4*r < Real.sqrt dur * E z := by
    have hp := mul_lt_mul_of_pos_left he (show 0 < Real.sqrt dur by linarith)
    linarith
  have hform := hshape z (by linarith [hz.1]) (by linarith [hz.2])
  rw [htime] at hform
  linarith

theorem offsets_window (d s t s₀ t₀ : ℝ)
    (h : s+t = s₀+t₀+d) (hs : s₀-d/8 < s) (ht : t₀-d/8 < t) :
    (s-s₀ ∈ Icc (d/2) (9*d/8)) ∨ (t-t₀ ∈ Icc (d/2) (9*d/8)) := by
  by_cases h' : d/2 ≤ s-s₀
  · exact Or.inl ⟨h',by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

/-- A and B are first-hit lower bounds. The endpoint cases are included in hgap. -/
theorem synchronized_exclusion (X Y A B : ℝ → ℝ) (r d c s₀ t₀ u₀ v₀ : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hc : 0 < c) (hc₀ : c=u₀+v₀)
    (hul : 0 ≤ u₀-2*r) (hvl : 0 ≤ v₀-2*r)
    (hA : ∀ s u, 0 ≤ s → 0 ≤ u → u ≤ X s → A u ≤ s)
    (hB : ∀ t v, 0 ≤ t → 0 ≤ v → v ≤ Y t → B v ≤ t)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hgap : ∀ u ∈ Icc 0 c, 2*r ≤ |u-u₀| →
      s₀+t₀+2*d < A u + B (c-u))
    (hbeforeX : s₀-d/8 < A (u₀-2*r)) (hbeforeY : t₀-d/8 < B (v₀-2*r))
    (hwinX : ∀ w ∈ Icc (d/2) (9*d/8), X (s₀+w) < u₀-2*r)
    (hwinY : ∀ w ∈ Icc (d/2) (9*d/8), Y (t₀+w) < v₀-2*r)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s+t=s₀+t₀+d) :
    X s + Y t < c := by
  by_contra! hbad
  let u := max 0 (min c (X s))
  have hb0 : 0 ≤ u := le_max_left _ _
  have hbc : u ≤ c := max_le hc.le (min_le_left _ _)
  have hab : 2*r ≤ |u-u₀| → False := by
    intro hdist
    have hf := hgap u ⟨hb0,hbc⟩ hdist
    have hA' : A u ≤ s := by
      by_cases hn : X s < 0
      · have hu : u=0 := max_eq_left (le_trans (min_le_right _ _) hn.le)
        rw [hu]
        simpa [hA0] using hs
      · exact hA s u hs hb0 (max_le (by linarith) (min_le_right _ _))
    have hB' : B (c-u) ≤ t := by
      by_cases hn : c ≤ X s
      · have hu : u=c := by simp [u,min_eq_left hn,hc.le]
        rw [hu,sub_self,hB0]
        exact ht
      · have hu : X s ≤ u := by rw [show u=max 0 (X s) by simp [u,min_eq_right (le_of_not_ge hn)]]; exact le_max_right _ _
        apply hB t (c-u) ht (sub_nonneg.mpr hbc)
        linarith
    linarith
  have hu := abs_lt.mp (lt_of_not_ge hab)
  have hx : u₀-2*r ≤ X s := by
    by_cases hn : X s < 0
    · have hh : u=0 := max_eq_left (le_trans (min_le_right _ _) hn.le)
      linarith [hu.1]
    · have hh : u ≤ X s := max_le (le_of_not_gt hn) (min_le_right _ _)
      linarith [hu.1]
  have hy : v₀-2*r ≤ Y t := by
    by_cases hn : c ≤ X s
    · have hh : u=c := by simp [u,min_eq_left hn,hc.le]
      linarith [hu.2]
    · have hh : X s ≤ u := by rw [show u=max 0 (X s) by simp [u,min_eq_right (le_of_not_ge hn)]]; exact le_max_right _ _
      linarith [hu.2]
  have hs' := lt_of_lt_of_le hbeforeX (hA s _ hs hul hx)
  have ht' := lt_of_lt_of_le hbeforeY (hB t _ ht hvl hy)
  rcases offsets_window d s t s₀ t₀ hsum hs' ht' with h|h
  · have hw := hwinX _ h
    rw [show s₀+(s-s₀)=s by ring] at hw
    exact (not_lt_of_ge hx) hw
  · have hw := hwinY _ h
    rw [show t₀+(t-t₀)=t by ring] at hw
    exact (not_lt_of_ge hy) hw

structure MarkedWindow (X : ℝ → ℝ) (r d s₀ u₀ : ℝ) where
  start : ℝ
  dur : ℝ
  level : ℝ
  depth : ℝ → ℝ
  start_nonneg : 0 ≤ start
  start_le : start ≤ d/8
  duration_lo : 4*d < dur
  duration_hi : dur ≤ 5*d
  level_le : level ≤ u₀+2*r
  mark : ∀ z ∈ Icc (1/16:ℝ) (1/3:ℝ), 2 < depth z
  shape : ∀ z, 0 ≤ z → z ≤ 1 → X (s₀+start+dur*z) = level - Real.sqrt dur * depth z

theorem shape_exclusion (X Y A B : ℝ → ℝ) (r d c s₀ t₀ u₀ v₀ : ℝ)
    (hr : 0 < r) (hd : d=r^2) (hc : 0 < c) (hc₀ : c=u₀+v₀)
    (hul : 0 ≤ u₀-2*r) (hvl : 0 ≤ v₀-2*r)
    (hA : ∀ s u, 0 ≤ s → 0 ≤ u → u ≤ X s → A u ≤ s)
    (hB : ∀ t v, 0 ≤ t → 0 ≤ v → v ≤ Y t → B v ≤ t)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hgap : ∀ u ∈ Icc 0 c, 2*r ≤ |u-u₀| → s₀+t₀+2*d < A u+B (c-u))
    (hbeforeX : s₀-d/8 < A (u₀-2*r)) (hbeforeY : t₀-d/8 < B (v₀-2*r))
    (WX : MarkedWindow X r d s₀ u₀) (WY : MarkedWindow Y r d t₀ v₀)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s+t=s₀+t₀+d) :
    X s+Y t < c := by
  have hd' : 0 < d := by rw [hd]; positivity
  exact synchronized_exclusion X Y A B r d c s₀ t₀ u₀ v₀ hr hd' hc hc₀ hul hvl
    hA hB hA0 hB0 hgap hbeforeX hbeforeY
    (excursion_window X WX.depth r d s₀ u₀ WX.start WX.dur WX.level
      hr hd WX.start_nonneg WX.start_le WX.duration_lo WX.duration_hi WX.level_le WX.mark WX.shape)
    (excursion_window Y WY.depth r d t₀ v₀ WY.start WY.dur WY.level
      hr hd WY.start_nonneg WY.start_le WY.duration_lo WY.duration_hi WY.level_le WY.mark WY.shape)
    s t hs ht hsum

theorem max_of_attained (X Y : ℝ → ℝ) (H c M : ℝ)
    (hall : ∀ s t, 0 ≤ s → 0 ≤ t → s+t=H → X s+Y t<c)
    (ha : ∃ s t, 0 ≤ s ∧ 0 ≤ t ∧ s+t=H ∧ M=X s+Y t) : M<c := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := ha
  exact hall s t hs ht hst
#print axioms shape_exclusion

#print axioms excursion_window
#print axioms synchronized_exclusion
end BrownianWindows
