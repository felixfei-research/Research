import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Set Filter Topology
open scoped BigOperators

noncomputable section
namespace RobinSmoothing

section Geometric

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure WallFamily (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  linear : ι → E →L[ℝ] ℝ
  offset : ι → ℝ
  separates : ∀ x y : E, x≠y → ∃ j, linear j x ≠ linear j y

def wall (W : WallFamily ι E) (j : ι) (x : E) : ℝ :=
  W.linear j x - W.offset j

def polytope (W : WallFamily ι E) : Set E :=
  {x | ∀ j, wall W j x < 0}

def expWalls (W : WallFamily ι E) (p : ℝ) (x : E) : ℝ :=
  ∑ j, Real.exp (p * wall W j x)

def expBody (W : WallFamily ι E) (p : ℝ) : Set E :=
  {x | expWalls W p x < 1}

theorem smooth_expWalls (W : WallFamily ι E) (p : ℝ) :
    ContDiff ℝ ⊤ (expWalls W p) := by
  unfold expWalls wall
  apply ContDiff.sum
  intro j _
  fun_prop

theorem expBody_open (W : WallFamily ι E) (p : ℝ) : IsOpen (expBody W p) :=
  isOpen_lt (smooth_expWalls W p).continuous continuous_const

theorem expBody_sub_polytope (W : WallFamily ι E) {p : ℝ} (hp : 0<p) :
    expBody W p ⊆ polytope W := by
  classical
  intro x hx j
  change expWalls W p x < 1 at hx
  have h1 : Real.exp (p*wall W j x) < 1 := by
    apply lt_of_le_of_lt _ hx
    exact Finset.single_le_sum (s := (Finset.univ : Finset ι))
      (f := fun k => Real.exp (p*wall W k x)) (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  have h2 : p*wall W j x < 0 := Real.exp_lt_one_iff.mp h1
  by_contra! hf
  exact (not_lt_of_ge (mul_nonneg hp.le hf)) h2

theorem scaled_polytope_sub_expBody (W : WallFamily ι E) {p t δ : ℝ}
    (hp : 0<p) (ht : 0≤t) (ht₁ : t<1) (hδ : 0<δ)
    (hmargin : ∀ j, δ ≤ W.offset j)
    (hsize : Real.log (Fintype.card ι : ℝ) < p*(1-t)*δ) :
    (fun x : E => t • x) '' polytope W ⊆ expBody W p := by
  rintro _ ⟨x,hx,rfl⟩
  have hcard : 0<(Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 (j : ι) : wall W j (t • x) ≤ -(1-t)*δ := by
    have hh := mul_le_mul_of_nonneg_left (hx j).le ht
    have hh' := mul_le_mul_of_nonneg_left (hmargin j) (sub_nonneg.mpr ht₁.le)
    simp only [wall, map_smul, smul_eq_mul] at hh ⊢
    linarith
  change expWalls W p (t • x) < 1
  calc
    _ ≤ ∑ _ : ι, Real.exp (- (p*(1-t)*δ)) := by
      apply Finset.sum_le_sum
      intro j _
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (h1 j) hp.le
      linarith
    _ = (Fintype.card ι : ℝ)*Real.exp (- (p*(1-t)*δ)) := by simp
    _ < 1 := by
      have h := Real.exp_lt_exp.mpr hsize
      rw [Real.exp_log hcard] at h
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_one (Real.exp_pos _)).2 h

theorem wall_affine (W : WallFamily ι E) (j : ι) (p a b : ℝ)
    (hab : a+b=1) (x y : E) :
    p*wall W j (a • x + b • y) = a*(p*wall W j x)+b*(p*wall W j y) := by
  simp only [wall,map_add,map_smul,smul_eq_mul]
  linear_combination p*(W.offset j)*hab

theorem expWalls_strictConvex (W : WallFamily ι E) {p : ℝ} (hp : 0<p) :
    StrictConvexOn ℝ univ (expWalls W p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hc (j : ι) :
      Real.exp (p * wall W j (a • x + b • y)) ≤
      a*Real.exp (p*wall W j x)+b*Real.exp (p*wall W j y) := by
    rw [wall_affine W j p a b hab x y]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  obtain ⟨j,hj⟩ := W.separates x y hxy
  have hdiff : p*wall W j x ≠ p*wall W j y := by
    intro h
    apply hj
    have h' := mul_left_cancel₀ hp.ne' h
    simp only [wall] at h'
    linarith
  have hc' :
      Real.exp (p * wall W j (a • x + b • y)) <
      a*Real.exp (p*wall W j x)+b*Real.exp (p*wall W j y) := by
    rw [wall_affine W j p a b hab x y]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hdiff ha hb hab
  unfold expWalls
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun j _ => hc j) ⟨j, Finset.mem_univ _, hc'⟩

theorem expWalls_closure_strictConvex (W : WallFamily ι E) {p : ℝ} (hp : 0<p) :
    StrictConvex ℝ {x | expWalls W p x ≤ 1} := by
  intro x hx y hy hxy a b ha hb hab
  have hstrict := (expWalls_strictConvex W hp).2 (mem_univ x) (mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at hstrict
  suffices expWalls W p (a • x + b • y) < 1 from
    interior_maximal (show expBody W p ⊆ {u | expWalls W p u ≤ 1} from
      fun _ hu => (show expWalls W p _ < 1 from hu).le) (expBody_open W p) this
  apply hstrict.trans_le
  have hx' : expWalls W p x ≤ 1 := hx
  have hy' : expWalls W p y ≤ 1 := hy
  linear_combination a*hx' +
    b*hy' + hab

end Geometric
end RobinSmoothing
