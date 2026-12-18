import SylvesterWitnessBase
namespace Sylvester

theorem riseFrom_mono {a b : Nat} (h : a≤b) {xs : List Nat}
    (hb : riseFrom b xs = true) : riseFrom a xs = true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [riseFrom,Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    exact ⟨h.trans_lt hb.1,hb.2⟩

def bounded (b : Nat) (xs : List Nat) : Bool := xs.all (fun x => decide (x ≤ b))
def certified (a b : Nat) (xs : List Nat) : Prop :=
  riseFrom a xs = true ∧ bounded b xs = true

theorem rise_join {a b : Nat} (hab : a≤b) (xs ys : List Nat)
    (hx : riseFrom a xs = true) (hu : bounded b xs = true)
    (hy : riseFrom b ys = true) : riseFrom a (xs++ys) = true := by
  induction xs generalizing a with
  | nil => exact riseFrom_mono hab hy
  | cons x xs ih =>
    simp only [List.cons_append,riseFrom,Bool.and_eq_true,decide_eq_true_eq] at hx ⊢
    simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hu
    exact ⟨hx.1,ih hu.1 hx.2 hu.2⟩

theorem certified_append {a b c : Nat} (hab : a≤b) (hbc : b≤c) {xs ys : List Nat}
    (hx : certified a b xs) (hy : certified b c ys) : certified a c (xs++ys) := by
  refine ⟨rise_join hab xs ys hx.1 hx.2 hy.1, ?_⟩
  have hp := hx.2
  have hq := hy.2
  simp only [bounded,List.all_eq_true, decide_eq_true_eq] at hp hq ⊢
  intro n hn
  rcases List.mem_append.mp hn with h1 | h2
  · exact (hp _ h1).trans hbc
  · exact hq _ h2

theorem certified_rising {a b : Nat} {xs : List Nat} (h : certified a b xs) :
    rising xs = true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hh : riseFrom a (x::xs) = true := h.1
    simp only [riseFrom,Bool.and_eq_true] at hh
    exact hh.2

end Sylvester
