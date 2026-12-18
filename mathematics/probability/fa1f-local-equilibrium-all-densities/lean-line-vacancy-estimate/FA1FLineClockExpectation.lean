import FA1FLineMarkerMoment
import FA1FLineClockCrossing
import Mathlib.Data.Nat.Choose.Basic
open scoped BigOperators
noncomputable section
namespace FA1FLine

variable {A : Type*} [Fintype A]

lemma lineWeight_sum (A : Type*) [Fintype A] [Nonempty A] (q : ℝ) :
    ∑ a : A × Bool, lineWeight q a=1 := by
  rw [Fintype.sum_prod_type]
  have H (a : A) : (∑ b : Bool,lineWeight q (a,b))=(Fintype.card A:ℝ)⁻¹ := by
    simp only [Fintype.sum_bool,lineWeight,if_true,Bool.false_eq_true,if_false]
    simp only [div_eq_mul_inv]
    ring
  simp only [H,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=A)).ne')

lemma lineWeight_sum_matching_site (site : A↪ℤ) [Nonempty A] {q : ℝ} (i : ℤ) :
    (∑ a : A × Bool, lineWeight q a * (if (eventOf site a).1=i then 1 else 0)) ≤
      (Fintype.card A:ℝ)⁻¹ := by
  classical
  rw [Fintype.sum_prod_type]
  have H (a : A) : (∑ b : Bool,lineWeight q (a,b) * (if (eventOf site (a,b)).1=i then 1 else 0)) =
      if site a=i then (Fintype.card A:ℝ)⁻¹ else 0 := by
    simp only [Fintype.sum_bool,lineWeight,if_true,Bool.false_eq_true,if_false,eventOf]
    by_cases E : site a=i
    · simp only [E,if_true,mul_one,div_eq_mul_inv]; ring
    · simp [E]
  simp only [H]
  by_cases has : ∃ x : A, site x=i
  · obtain ⟨a,ha⟩ := has
    simp only [← ha,site.injective.eq_iff]
    simp
  · have hn (a : A) : ¬site a=i := fun h=>has ⟨a,h⟩
    simp [hn,inv_nonneg]

/-- Weighted iid site/proposal words before Poissonization. The caller
observes a single chronological tape shared by all compared layouts. -/
def wordExpectation (site : A→ℤ) (q : ℝ) : ℕ→ (List Ring→ℝ) → ℝ
  | 0, F => F []
  | k+1, F => ∑ a : A × Bool, lineWeight q a *
      wordExpectation site q k (fun l=>F (eventOf site a :: l))

lemma wordExpectation_congr (site : A→ℤ) (q : ℝ) (k : ℕ) {F G : List Ring→ℝ}
    (h : ∀ l, l.length=k → F l=G l) :
    wordExpectation site q k F=wordExpectation site q k G := by
  induction k generalizing F G with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold wordExpectation
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    exact ih (fun l hl=>h _ (by simp [hl]))

lemma wordExpectation_mono (site : A→ℤ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (k : ℕ)
    {F G : List Ring→ℝ} (h : ∀ l, l.length=k → F l≤G l) :
    wordExpectation site q k F≤wordExpectation site q k G := by
  induction k generalizing F G with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold wordExpectation
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih (fun l hl=>h _ (by simp [hl]))) (lineWeight_nonneg hq hQ a)

lemma wordExpectation_const (site : A→ℤ) [Nonempty A] (q C : ℝ) (k : ℕ) :
    wordExpectation site q k (fun _=>C)=C := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [wordExpectation,ih,←Finset.sum_mul,lineWeight_sum,one_mul]

lemma wordExpectation_add (site : A→ℤ) (q : ℝ) (k : ℕ) (F G : List Ring→ℝ) :
    wordExpectation site q k (fun l=>F l + G l) =
    wordExpectation site q k F+wordExpectation site q k G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    simp_rw [wordExpectation,ih,mul_add,Finset.sum_add_distrib]

lemma wordExpectation_scale (site : A→ℤ) (q C : ℝ) (k : ℕ) (F : List Ring→ℝ) :
    wordExpectation site q k (fun l=>C*F l) = C*wordExpectation site q k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp_rw [wordExpectation,ih,mul_left_comm _ C,←Finset.mul_sum]

def clockExpectation (site : A→ℤ) (q t : ℝ) (F : List Ring→ℝ) : ℝ :=
  Real.exp (-((Fintype.card A:ℝ)*t)) * ∑' k : ℕ, ((Fintype.card A:ℝ)*t)^k/(k.factorial:ℝ) *
    wordExpectation site q k F

lemma wordCountMoment_actual (site : A→ℤ) (q θ : ℝ) (k : ℕ) (y : Tracked) :
    wordExpectation site q k (fun l=>Real.exp (θ*((runMarked l y).2:ℝ))) =
      countMoment site q θ k y := by
  induction k generalizing y with
  | zero => simp [wordExpectation,countMoment,runMarked]
  | succ k ih =>
    unfold wordExpectation countMoment
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [runMarked,Nat.cast_add,mul_add,Real.exp_add,wordExpectation_scale,ih]
    ring

theorem actual_clockCountMoment {q θ t : ℝ} (site : A↪ℤ) [Nonempty A]
    (hq : 0≤q) (hQ : q≤1) (hθ : 0≤θ) (ht : 0≤t) (y : Tracked) :
    clockExpectation site q t (fun l=>Real.exp (θ*((runMarked l y).2:ℝ))) ≤
      Real.exp ((1-q)*t*(Real.exp θ-1)) := by
  simp only [clockExpectation,wordCountMoment_actual]
  exact continuousCountMoment_poisson_domination site hq hQ hθ ht y

#print axioms actual_clockCountMoment
end FA1FLine
