import MakFiniteSampledTrace
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The lower layer counts actual finite walks, not shortest walks in
an assumed locally finite sampled tree. -/
inductive Near (G : V→V→Prop) (root : V) : ℕ→V→Prop where
  | zero : Near G root 0 root
  | stay {j x} : Near G root j x → Near G root (j+1) x
  | step {j x y} : Near G root j x → G x y → Near G root (j+1) y

theorem Near.mono_rel {G H : V→V→Prop} {o x : V} {r : ℕ} (p : Near G o r x)
    (h : ∀ a b,G a b→H a b) : Near H o r x := by
  induction p with
  | zero => exact .zero
  | stay _ hi => exact .stay hi
  | step _ hp hi => exact .step hi (h _ _ hp)

def endpoints (N : Network V E) (e : E) (x y : V) : Prop :=
  (N.head e=x ∧ N.tail e=y) ∨ (N.head e=y ∧ N.tail e=x)

def costAdj (N : Network V E) (label : E→ℝ) (S : ℝ) (x y : V) : Prop :=
  ∃ e, endpoints N e x y ∧ label e≤S

def sampledAdj (N : Network V E) (m : E→Bool) (x y : V) : Prop :=
  ∃ e, endpoints N e x y ∧ m e=true

def sampledCutAdj (N : Network V E) (label : E→ℝ) (m : E→Bool) (S : ℝ) (x y : V) : Prop :=
  ∃ e, endpoints N e x y ∧ m e=true ∧ label e≤S

theorem sampledCut_monotone (N : Network V E) (label : E→ℝ) (m : E→Bool)
    {A B : ℝ} (h : A≤B) (x y) : sampledCutAdj N label m A x y → sampledCutAdj N label m B x y := by
  rintro ⟨e,he,hm,hl⟩
  exact ⟨e,he,hm,hl.trans h⟩

/-- Actual prefix-by-prefix comparison. If a marked walk first uses
an excessive edge, its preceding vertex belongs to the physical previous
cost window, not an assumed tight ball of the sampled process. -/
theorem actual_sampled_ball_agrees
    (N : Network V E) (label : E→ℝ) (m : E→Bool) (o : V)
    (S : ℕ→ℝ) (hS : Monotone S) (r : ℕ)
    (hGood : ∀ j<r,∀ x,Near (costAdj N label (S j)) o j x →
      ∀ e,(N.head e=x ∨ N.tail e=x) → m e=true → label e≤S (j+1)) :
    ∀ x,Near (sampledAdj N m) o r x ↔ Near (sampledCutAdj N label m (S r)) o r x := by
  have hf {d x} (p : Near (sampledAdj N m) o d x) : d≤r →
      Near (sampledCutAdj N label m (S d)) o d x := by
    induction p with
    | zero => exact fun _ => .zero
    | @stay j x p ih =>
      intro h
      exact .stay ((ih ((Nat.le_succ j).trans h)).mono_rel (sampledCut_monotone N label m (hS (Nat.le_succ j))))
    | @step j x y p hxy ih =>
      intro h
      have hp := ih ((Nat.le_succ j).trans h)
      have hP := hp.mono_rel (H := costAdj N label (S j)) (by
        rintro a b ⟨e,he,_,hc⟩
        exact ⟨e,he,hc⟩)
      obtain ⟨e,he,hm⟩ := hxy
      have hEnd : N.head e=x ∨ N.tail e=x := he.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.2)
      exact .step (hp.mono_rel (sampledCut_monotone N label m (hS (Nat.le_succ j))))
        ⟨e,he,hm,hGood j (Nat.lt_of_succ_le h) x hP e hEnd hm⟩
  intro x
  exact ⟨fun p => hf p le_rfl,fun p => p.mono_rel (by
    rintro a b ⟨e,he,hm,_⟩
    exact ⟨e,he,hm⟩)⟩

end MakWindow
