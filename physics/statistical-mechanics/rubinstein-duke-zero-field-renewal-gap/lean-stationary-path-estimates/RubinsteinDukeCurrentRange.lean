import RubinsteinDukeRankWindowSurvival

open Finset
namespace RubinsteinDuke

/-- Minimum and maximum actual cumulative left-reservoir current over
all prefixes, including the zero-length initial prefix. -/
def rdLeftCurrentExtrema {n:ℕ}(S:Finset (Fin (n+1))):
    List (RDAttempt n)→ℤ×ℤ
 | []=>(0,0)
 | a::as=>
   let z:=rdLeftCurrentExtrema (rdAttemptNext S a) as
   (min 0 (rdAttemptLeftIncrement S a+z.1),max 0 (rdAttemptLeftIncrement S a+z.2))

/-- Whole native occupation history lies in the specified real number band. -/
def rdOccupationWordBand {n:ℕ}(S:Finset (Fin (n+1)))(K E:ℝ):
    List (RDAttempt n)→Prop
 | []=>|(S.card:ℝ)-K|≤E
 | a::as=>|(S.card:ℝ)-K|≤E ∧ rdOccupationWordBand (rdAttemptNext S a) K E as

theorem rd_left_current_extrema_order {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (rdLeftCurrentExtrema S as).1≤0 ∧ 0≤(rdLeftCurrentExtrema S as).2:=by
  cases as <;> simp [rdLeftCurrentExtrema]

theorem rd_rank_window_lower_current_min {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (rdRankWindow S as).1=1-(rdLeftCurrentExtrema S as).1:=by
  induction as generalizing S with
  | nil=>simp [rdRankWindow,rdLeftCurrentExtrema]
  | cons a as ih=>
    simp only [rdRankWindow,rdLeftCurrentExtrema,ih]
    by_cases h : rdAttemptLeftIncrement S a+(rdLeftCurrentExtrema (rdAttemptNext S a) as).1≤0
    · rw [min_eq_right h,max_eq_right] <;> omega
    · rw [min_eq_left (by omega),max_eq_left] <;> omega

/-- Upper rank endpoint differs from the constant-particle-number upper
endpoint by at most the actual whole-history occupation band. -/
theorem rd_rank_window_upper_current_max {n:ℕ}(S:Finset (Fin (n+1)))(K E:ℝ)
    (as:List (RDAttempt n))(h:rdOccupationWordBand S K E as):
    |((rdRankWindow S as).2:ℝ)-(K-((rdLeftCurrentExtrema S as).2:ℝ))|≤E:=by
  induction as generalizing S with
  | nil=>simpa [rdRankWindow,rdLeftCurrentExtrema,rdOccupationWordBand] using h
  | cons a as ih=>
    have hS:=h.1
    have hT:=ih _ h.2
    simp only [rdRankWindow,rdLeftCurrentExtrema]
    push_cast
    rw [abs_le] at hS hT ⊢
    constructor
    · rw [le_sub_iff_add_le,le_min_iff]
      constructor
      · have H:0≤max (0:ℝ) ((rdAttemptLeftIncrement S a:ℝ)+
           ((rdLeftCurrentExtrema (rdAttemptNext S a) as).2:ℝ)):=le_max_left _ _
        linarith [hS.1]
      · have H:((rdAttemptLeftIncrement S a:ℝ)+
           ((rdLeftCurrentExtrema (rdAttemptNext S a) as).2:ℝ))≤max 0 ((rdAttemptLeftIncrement S a:ℝ)+
           ((rdLeftCurrentExtrema (rdAttemptNext S a) as).2:ℝ)):=le_max_right _ _
        linarith [hT.1]
    · rw [sub_le_iff_le_add]
      by_cases hh:0≤((rdAttemptLeftIncrement S a:ℝ)+
           ((rdLeftCurrentExtrema (rdAttemptNext S a) as).2:ℝ))
      · rw [max_eq_right hh]
        linarith [min_le_right (S.card:ℝ) (((rdRankWindow (rdAttemptNext S a) as).2:ℝ)-(rdAttemptLeftIncrement S a:ℝ)),hT.2]
      · rw [max_eq_left (by linarith : ((rdAttemptLeftIncrement S a:ℝ)+
           ((rdLeftCurrentExtrema (rdAttemptNext S a) as).2:ℝ))≤0)]
        linarith [min_le_left (S.card:ℝ) (((rdRankWindow (rdAttemptNext S a) as).2:ℝ)-(rdAttemptLeftIncrement S a:ℝ)),hS.2]

#print axioms rd_left_current_extrema_order
#print axioms rd_rank_window_lower_current_min
#print axioms rd_rank_window_upper_current_max
end RubinsteinDuke
