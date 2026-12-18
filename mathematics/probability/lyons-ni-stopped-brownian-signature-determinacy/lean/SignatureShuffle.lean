import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace SignatureShuffle

def shuffles {A : Type*} : List A → List A → List (List A)
  | [], v => [v]
  | a::u, [] => [a::u]
  | a::u, b::v =>
    (shuffles u (b::v)).map (a::·) ++ (shuffles (a::u) v).map (b::·)
termination_by u v => u.length + v.length
decreasing_by all_goals simp_wf

theorem shuffle_length {A : Type*} (u v : List A) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles.induct with
  | case1 v => simp [shuffles]
  | case2 a u => simp [shuffles, List.length_cons]
  | case3 a u b v ih₁ ih₂ =>
    simp only [shuffles, List.length_append, List.length_map, List.length_cons]
    rw [ih₁, ih₂]
    simp only [List.length_cons]
    rw [show u.length + 1 + (v.length + 1) = (u.length + v.length + 1) + 1 by omega,
      Nat.choose_succ_succ]
    have ha : u.length + (v.length + 1) = u.length + v.length + 1 := by omega
    have hb : u.length + 1 + v.length = u.length + v.length + 1 := by omega
    rw [ha, hb]

abbrev Poly (A : Type*) := List (ℝ × List A)

noncomputable def eval {A : Type*} (g : List A → ℝ) (p : Poly A) : ℝ :=
  (p.map fun t => t.1 * g t.2).sum

def monProduct {A : Type*} (t s : ℝ × List A) : Poly A :=
  (shuffles t.2 s.2).map fun w => (t.1*s.1, w)

def product {A : Type*} (p q : Poly A) : Poly A :=
  p.flatMap fun t => q.flatMap (monProduct t)

def GroupLike {A : Type*} (g : List A → ℝ) : Prop :=
  g [] = 1 ∧ ∀ u v, g u*g v = ((shuffles u v).map g).sum

theorem eval_append {A : Type*} (g : List A → ℝ) (p q : Poly A) :
    eval g (p++q) = eval g p + eval g q := by
  simp [eval]

theorem eval_mon {A : Type*} {g : List A → ℝ} (hg : GroupLike g)
    (t s : ℝ × List A) :
    eval g (monProduct t s) = (t.1*g t.2)*(s.1*g s.2) := by
  simp only [eval, monProduct, List.map_map, Function.comp_def]
  have he (c : ℝ) (l : List (List A)) :
      (l.map fun w => c*g w).sum = c*(l.map g).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [he, ← hg.2]
  ring

theorem eval_product {A : Type*} {g : List A → ℝ} (hg : GroupLike g)
    (p q : Poly A) : eval g (product p q) = eval g p * eval g q := by
  have h (t : ℝ × List A) (q : Poly A) :
      eval g (q.flatMap (monProduct t)) = (t.1*g t.2) * eval g q := by
    induction q with
    | nil => simp [eval]
    | cons s q ih =>
      simp only [List.flatMap_cons, eval_append, eval_mon hg, ih]
      simp only [eval, List.map_cons, List.sum_cons]
      ring
  induction p with
  | nil => simp [product, eval]
  | cons t p ih =>
    simp only [product, List.flatMap_cons, eval_append, h]
    change _ + eval g (product p q) = _
    rw [ih]
    simp only [eval, List.map_cons, List.sum_cons]
    ring

noncomputable def gram {A : Type*} (moment : List A → ℝ) (p q : Poly A) : ℝ :=
  eval moment (product p q)

theorem equal_gram {A : Type*} {μ ν : List A → ℝ}
    (h : ∀ w, μ w = ν w) (p q : Poly A) : gram μ p q = gram ν p q := by
  rw [show μ = ν from funext h]

theorem null_compatible {A : Type*} {μ ν : List A → ℝ}
    (h : ∀ w, μ w = ν w) (p : Poly A) :
    gram μ p p = 0 ↔ gram ν p p = 0 := by
  rw [equal_gram h]

theorem represented_gram {A X : Type*} {g : X → List A → ℝ}
    (hg : ∀ x, GroupLike (g x))
    (L : (X → ℝ) →+ ℝ) (hL : ∀ (c : ℝ) (f : X → ℝ), L (fun x => c*f x) = c*L f)
    (p q : Poly A) :
    L (fun x => eval (g x) p * eval (g x) q) =
      gram (fun w => L (fun x => g x w)) p q := by
  simp_rw [← eval_product (hg _)]
  unfold gram
  generalize product p q = v
  induction v with
  | nil => change L 0 = 0; exact L.map_zero
  | cons t v ih =>
    simp only [eval, List.map_cons, List.sum_cons]
    rw [show (fun x => t.1 * g x t.2 + ((List.map (fun a => a.1 * g x a.2) v).sum)) =
        ((fun x => t.1 * g x t.2) + (fun x => eval (g x) v)) from rfl,
      map_add, hL, ih]
    rfl

theorem equal_expected_gram {A X Y : Type*}
    {g : X → List A → ℝ} {k : Y → List A → ℝ}
    (hg : ∀ x, GroupLike (g x)) (hk : ∀ y, GroupLike (k y))
    (L : (X → ℝ) →+ ℝ) (M : (Y → ℝ) →+ ℝ)
    (hL : ∀ (c : ℝ) (f : X → ℝ), L (fun x => c*f x) = c*L f)
    (hM : ∀ (c : ℝ) (f : Y → ℝ), M (fun y => c*f y) = c*M f)
    (hm : ∀ w, L (fun x => g x w) = M (fun y => k y w))
    (p q : Poly A) :
    L (fun x => eval (g x) p * eval (g x) q) =
      M (fun y => eval (k y) p * eval (k y) q) := by
  rw [represented_gram hg L hL, represented_gram hk M hM]
  exact equal_gram hm p q

end SignatureShuffle
#print axioms SignatureShuffle.shuffle_length
#print axioms SignatureShuffle.eval_product
#print axioms SignatureShuffle.equal_expected_gram
#print axioms SignatureShuffle.null_compatible
