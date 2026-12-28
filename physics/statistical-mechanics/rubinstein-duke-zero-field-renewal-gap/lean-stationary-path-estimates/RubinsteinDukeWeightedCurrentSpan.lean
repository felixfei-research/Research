import RubinsteinDukeNativeCurrent
open Finset
namespace RubinsteinDuke

noncomputable def rdWeightedCurrentExtrema {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1))):
    List (RDAttempt n)→ℝ×ℝ
 | []=>(0,0)
 | a::as=>
   let z:=rdWeightedCurrentExtrema d (rdAttemptNext S a) as
   (min 0 (rdAttemptCurrentIncrement d S a+z.1),max 0 (rdAttemptCurrentIncrement d S a+z.2))

def rdHeightWordBand {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(K E:ℝ):
    List (RDAttempt n)→Prop
 | []=>|rdActualHeight n d S-K|≤E
 | a::as=>|rdActualHeight n d S-K|≤E ∧ rdHeightWordBand d (rdAttemptNext S a) K E as

theorem rd_min_pair_error (a b c d E:ℝ)(h1:|a-c|≤E)(h2:|b-d|≤E):
    |min a b-min c d|≤E:=by
  rw [abs_le] at *
  rw [le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rcases le_total a b with hab|hab
    · rw [min_eq_left hab]
      linarith [min_le_left c d]
    · rw [min_eq_right hab]
      linarith [min_le_right c d]
  · rcases le_total c d with hcd|hcd
    · rw [min_eq_left hcd]
      linarith [min_le_left a b]
    · rw [min_eq_right hcd]
      linarith [min_le_right a b]

theorem rd_max_pair_error (a b c d E:ℝ)(h1:|a-c|≤E)(h2:|b-d|≤E):
    |max a b-max c d|≤E:=by
  rw [abs_le] at *
  rw [le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rcases le_total c d with hcd|hcd
    · rw [max_eq_right hcd]
      linarith [le_max_right a b]
    · rw [max_eq_left hcd]
      linarith [le_max_left a b]
  · rcases le_total a b with hab|hab
    · rw [max_eq_right hab]
      linarith [le_max_right c d]
    · rw [max_eq_left hab]
      linarith [le_max_left c d]

/-- The same initial height shift is used for both extrema, so it
cancels in the span, without a loss from two initial fluctuations. -/
theorem rd_native_current_extrema_height_error {n:ℕ}(d:ℝ)(hd:0≤d)
    (S:Finset (Fin (n+1)))(K E:ℝ)(as:List (RDAttempt n))
    (h:rdHeightWordBand d S K E as):
    |((rdLeftCurrentExtrema S as).1:ℝ)+rdActualHeight n d S-
       ((rdWeightedCurrentExtrema d S as).1+K)|≤E ∧
    |((rdLeftCurrentExtrema S as).2:ℝ)+rdActualHeight n d S-
       ((rdWeightedCurrentExtrema d S as).2+K)|≤E:=by
  induction as generalizing S with
  | nil=>simpa [rdHeightWordBand,rdLeftCurrentExtrema,rdWeightedCurrentExtrema] using And.intro h h
  | cons a as ih=>
    let T:=rdAttemptNext S a
    have H:=rd_native_left_weighted_height d hd S a
    have hS:|rdActualHeight n d S-K|≤E:=h.1
    have hT:=ih T h.2
    simp only [rdLeftCurrentExtrema,rdWeightedCurrentExtrema]
    push_cast
    simp only [← min_add_add_right,← max_add_add_right]
    simp only [zero_add]
    constructor
    · apply rd_min_pair_error _ _ _ _ _ hS
      convert hT.1 using 1; dsimp [T]; rw [H]; congr 1; ring
    · apply rd_max_pair_error _ _ _ _ _ hS
      convert hT.2 using 1; dsimp [T]; rw [H]; congr 1; ring

theorem rd_native_current_span_height_error {n:ℕ}(d:ℝ)(hd:0≤d)
    (S:Finset (Fin (n+1)))(K E:ℝ)(as:List (RDAttempt n))
    (h:rdHeightWordBand d S K E as):
    |((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)-
       ((rdWeightedCurrentExtrema d S as).2-(rdWeightedCurrentExtrema d S as).1)|≤2*E:=by
  have H:=rd_native_current_extrema_height_error d hd S K E as h
  have h1:=abs_le.mp H.1
  have h2:=abs_le.mp H.2
  rw [abs_le]; constructor <;> linarith

theorem rd_word_not_bad_height_band (n:ℕ)(d ε:ℝ)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdWordHit (rdBadConfiguration n d ε) S as):
    rdHeightWordBand d S (rdExpectation (occDensity d) (rdActualHeight n d)) (ε*rdLength n) as:=by
  have hN:0<rdLength n:=rd_length_pos n
  have H:∀ T:Finset (Fin (n+1)),¬rdBadConfiguration n d ε T→
      |rdActualHeight n d T-rdExpectation (occDensity d) (rdActualHeight n d)|≤ε*rdLength n:=by
    intro T ht
    unfold rdBadConfiguration at ht
    simp only [not_or,not_le] at ht
    have he: |rdActualHeight n d T-rdExpectation (occDensity d) (rdActualHeight n d)|/rdLength n<ε:=ht.2.1
    exact ((div_lt_iff₀ hN).mp he).le
  induction as generalizing S with
  | nil=>exact H S h
  | cons a as ih=>
    change ¬(rdBadConfiguration n d ε S ∨ rdWordHit (rdBadConfiguration n d ε) (rdAttemptNext S a) as) at h
    exact ⟨H S (not_or.mp h).1,ih _ (not_or.mp h).2⟩

theorem rd_native_current_span_error_good_word (n:ℕ)(d ε:ℝ)(hd:0≤d)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (h:¬rdWordHit (rdBadConfiguration n d ε) S as):
    |((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)-
       ((rdWeightedCurrentExtrema d S as).2-(rdWeightedCurrentExtrema d S as).1)|≤2*ε*rdLength n:=by
  convert rd_native_current_span_height_error d hd S _ _ as (rd_word_not_bad_height_band n d ε S as h) using 1 <;> ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_current_extrema_height_error
#print axioms RubinsteinDuke.rd_native_current_span_height_error

#print axioms RubinsteinDuke.rd_word_not_bad_height_band
#print axioms RubinsteinDuke.rd_native_current_span_error_good_word
