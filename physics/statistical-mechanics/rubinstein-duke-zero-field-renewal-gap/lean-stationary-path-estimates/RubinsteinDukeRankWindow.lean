import RubinsteinDukeActualPathRank

open Finset
namespace RubinsteinDuke

/-- Native mark at the end of a finite attempt word. -/
def rdAttemptWordMark {n:ℕ}(S:Finset (Fin (n+1)))(m:Option (Fin (n+1))):
    List (RDAttempt n)→Option (Fin (n+1))
 | []=>m
 | a::as=>rdAttemptWordMark (rdAttemptNext S a) (rdAttemptMarkNext S m a) as

/-- Feasible initial rank interval for the complete actual occupation path.
Each attempt changes the left current, so the next feasible interval is
translated back before intersecting with the present occupied ranks. -/
def rdRankWindow {n:ℕ}(S:Finset (Fin (n+1))):List (RDAttempt n)→ℤ×ℤ
 | []=>(1,S.card)
 | a::as=>
   let w:=rdRankWindow (rdAttemptNext S a) as
   (max 1 (w.1-rdAttemptLeftIncrement S a),min (S.card:ℤ) (w.2-rdAttemptLeftIncrement S a))

theorem rd_rank_window_bounds {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    1≤(rdRankWindow S as).1 ∧ (rdRankWindow S as).2≤(S.card:ℤ):=by
  cases as <;> simp [rdRankWindow]

theorem rd_attempt_word_none {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdAttemptWordMark S none as=none:=by
  induction as generalizing S with
  | nil=>rfl
  | cons a as ih=>
    have he:=rd_event_none_absorbing (rd_attempt_marked_event S none (by simp) a)
    simp [rdAttemptWordMark,he,ih]

/-- Exact survival criterion for every deterministic word of native clocks,
not merely for a surrogate current or for a terminal rank test. -/
theorem rd_actual_attempt_word_survival_iff {n:ℕ}(S:Finset (Fin (n+1)))(r:Fin (n+1))
    (hr:r∈S)(as:List (RDAttempt n)):
    rdAttemptWordMark S (some r) as≠none ↔
      (rdRankWindow S as).1≤(actualRank S r:ℤ) ∧ (actualRank S r:ℤ)≤(rdRankWindow S as).2:=by
  induction as generalizing S r with
  | nil=>
    obtain ⟨h1,h2⟩:=actualRank_valid S r hr
    simp [rdAttemptWordMark,rdRankWindow]
    omega
  | cons a as ih=>
    have he:=rd_attempt_marked_event S (some r) (by intro i hi; simp at hi; simpa [←hi] using hr) a
    have H:=rd_event_rank_or_kill he hr
    have hb:=actualRank_valid S r hr
    have hw:=rd_rank_window_bounds (rdAttemptNext S a) as
    cases hm:rdAttemptMarkNext S (some r) a with
    | none=>
      have hn:=H.2 hm
      simp [rdAttemptWordMark,hm,rd_attempt_word_none,rdRankWindow,max_le_iff,le_min_iff]
      omega
    | some q=>
      obtain ⟨hq,hqr⟩:=H.1 q hm
      rw [rdAttemptWordMark,hm,ih _ _ hq]
      simp only [rdRankWindow,max_le_iff,le_min_iff]
      omega

#print axioms rd_rank_window_bounds
#print axioms rd_attempt_word_none
#print axioms rd_actual_attempt_word_survival_iff
end RubinsteinDuke
