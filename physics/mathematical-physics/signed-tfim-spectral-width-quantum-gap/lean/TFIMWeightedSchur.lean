import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul

namespace SignedTFIM
open scoped Matrix BigOperators

noncomputable def expTilted {ι : Type*} (d : ι → ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.exp (d i-d j)*S i j

noncomputable def coshTilted {ι : Type*} (d : ι → ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.cosh (d i-d j)*S i j

def quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i*A i j*x j

theorem quadratic_symm_mirror {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadratic (fun i j => A j i) x = quadratic A x := by
  unfold quadratic
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_expTilted_eq_coshTilted {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (S : Matrix ι ι ℝ) (hS : ∀ i j, S i j=S j i) (x : ι → ℝ) :
    quadratic (expTilted d S) x = quadratic (coshTilted d S) x := by
  have H : 2*quadratic (coshTilted d S) x =
      quadratic (expTilted d S) x + quadratic (fun i j => expTilted d S j i) x := by
    unfold quadratic
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold coshTilted expTilted
    rw [Real.cosh_eq,show -(d i-d j)=d j-d i by ring, ← hS i j]
    ring
  rw [quadratic_symm_mirror (expTilted d S) x] at H
  linarith

theorem quadratic_abs_schur {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ)
    (M : ℝ) (hA : ∀ i j, A i j = A j i) (hrow : ∀ i, ∑ j, |A i j| ≤ M) :
    quadratic A x ≤ M*(∑ i, (x i)^2) := by
  have H (i j : ι) : x i*A i j*x j ≤ |A i j| *((x i)^2+(x j)^2)/2 := by
    have ha := le_abs_self (x i*A i j*x j)
    simp only [abs_mul] at ha
    have hb : |x i| * |x j| ≤ ((x i)^2+(x j)^2)/2 := by
      nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
    exact ha.trans (by
      calc
        _ = |A i j| *(|x i| * |x j|) := by ring
        _ ≤ |A i j| *(((x i)^2+(x j)^2)/2) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = _ := by ring)
  unfold quadratic
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => H i j))
  apply h.trans
  have H1 : (∑ i, ∑ j, |A i j| *(x i)^2) ≤ M*(∑ i,(x i)^2) := by
    simp only [← Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
  have H2 : (∑ i, ∑ j, |A i j| *(x j)^2) ≤ M*(∑ i,(x i)^2) := by
    rw [Finset.sum_comm]
    simpa only [hA] using H1
  have Hsplit :
      (∑ i, ∑ j, |A i j| *((x i)^2+(x j)^2)/2)=
        ((∑ i, ∑ j, |A i j| *(x i)^2)+(∑ i, ∑ j, |A i j| *(x j)^2))/2 := by
    simp only [div_eq_mul_inv,mul_add,← Finset.sum_mul, Finset.sum_add_distrib]
  rw [Hsplit]
  linarith

theorem expTilted_quadratic_schur {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (S : Matrix ι ι ℝ) (hS : ∀ i j, S i j=S j i) (x : ι → ℝ)
    (M : ℝ) (hrow : ∀ i, ∑ j, |S i j| * Real.cosh (d i-d j) ≤ M) :
    quadratic (expTilted d S) x ≤ M*(∑ i,(x i)^2) := by
  rw [quadratic_expTilted_eq_coshTilted d S hS]
  refine quadratic_abs_schur _ _ _ (fun i j => ?_) (fun i => ?_)
  · simp only [coshTilted]
    rw [← Real.cosh_neg (d j-d i), neg_sub, hS]
  · simpa only [coshTilted,abs_mul,abs_of_nonneg (Real.cosh_pos _).le,mul_comm] using hrow i

#print axioms expTilted_quadratic_schur
end SignedTFIM
