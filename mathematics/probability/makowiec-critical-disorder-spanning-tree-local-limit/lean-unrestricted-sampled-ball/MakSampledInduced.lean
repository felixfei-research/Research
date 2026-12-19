import MakFiniteDegreeExpect
open Filter Finset MeasureTheory Set
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem Near.prepend {G : V→V→Prop} {o x y : V} {j : ℕ}
    (p : Near G x j y) (h : G o x) : Near G o (j+1) y := by
  induction p with
  | zero => exact .step .zero h
  | stay _ ih => exact .stay ih
  | step _ hs ih => exact .step ih hs

theorem Near.add_steps {G : V→V→Prop} {o x : V} {j : ℕ} (p : Near G o j x) (k : ℕ) :
    Near G o (j+k) x := by
  induction k with
  | zero => simpa using p
  | succ k ih => exact .stay ih

theorem near_graph_walk_iff (G : SimpleGraph V) (o x : V) (r : ℕ) :
    Near G.Adj o r x ↔ ∃ w : G.Walk o x, w.length≤r := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨.nil,by simp⟩
    | stay _ hi =>
      obtain ⟨w,hw⟩ := hi
      exact ⟨w,hw.trans (Nat.le_succ _)⟩
    | step _ hxy hi =>
      obtain ⟨w,hw⟩ := hi
      exact ⟨w.concat hxy,by simpa using Nat.succ_le_succ hw⟩
  · rintro ⟨w,hw⟩
    have hl : Near G.Adj o w.length x := by
      clear hw
      induction w with
      | nil => exact .zero
      | cons h p ih => simpa using (ih.prepend h)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hw
    exact hk ▸ hl.add_steps k

/-- Reaching the same vertices alone does not identify a labelled induced
subgraph. This extra generation proves that every actual marked edge
incident to a reached vertex has cost at most the final threshold. -/
theorem sampled_induced_labelled_ball
    (N : Network V E) (label : E→ℝ) (m : E→Bool) (o : V)
    (S : ℕ→ℝ) (hS : Monotone S) (r : ℕ)
    (hGood : ∀ j<r+1,∀ x,Near (costAdj N label (S j)) o j x →
      ∀ e,(N.head e=x ∨ N.tail e=x) → m e=true → label e≤S (j+1)) :
    (∀ x,Near (sampledAdj N m) o r x ↔ Near (sampledCutAdj N label m (S (r+1))) o r x) ∧
    (∀ x,Near (sampledAdj N m) o r x →
      ∀ e,(N.head e=x ∨ N.tail e=x) → m e=true → label e≤S (r+1)) := by
  have hV := actual_sampled_ball_agrees N label m o S hS r
    (fun j hj => hGood j (hj.trans (Nat.lt_succ_self r)))
  refine ⟨?_,?_⟩
  · intro x
    constructor
    · exact fun h => ((hV x).mp h).mono_rel (sampledCut_monotone N label m (hS (Nat.le_succ r)))
    · intro h
      exact h.mono_rel (by rintro _ _ ⟨e,he,hm,_⟩; exact ⟨e,he,hm⟩)
  · intro x hx
    apply hGood r (Nat.lt_succ_self r) x
    exact ((hV x).mp hx).mono_rel (by rintro _ _ ⟨e,he,_,hL⟩; exact ⟨e,he,hL⟩)

end MakWindow
