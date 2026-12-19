import WassersteinQuarticLower
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace HermiteGap

def quarticEditX (x y : ℝ) : ℝ :=
  hermiteScalar x + (1/64)*(x*(y^3-3*y)-hermiteScalar x*hermiteScalar y)

def quarticEditY (x y : ℝ) : ℝ :=
  hermiteScalar y + (1/64)*(y*(x^3-3*x)-hermiteScalar x*hermiteScalar y)

def quarticEditCost (z : Plane) : ℝ :=
  (quarticEditX z.1 z.2 ^ 2 + quarticEditY z.1 z.2 ^ 2)^2

def editPowers : Fin 61 → ℕ × ℕ := ![(0,0), (0,2), (0,4), (0,6), (0,8), (1,1), (1,3), (1,5), (1,7), (1,9), (2,0), (2,2), (2,4), (2,6), (2,8), (2,10), (3,1), (3,3), (3,5), (3,7), (3,9), (3,11), (4,0), (4,2), (4,4), (4,6), (4,8), (4,10), (4,12), (5,1), (5,3), (5,5), (5,7), (5,9), (5,11), (6,0), (6,2), (6,4), (6,6), (6,8), (6,10), (7,1), (7,3), (7,5), (7,7), (7,9), (8,0), (8,2), (8,4), (8,6), (8,8), (9,1), (9,3), (9,5), (9,7), (10,2), (10,4), (10,6), (11,3), (11,5), (12,4)]
def editCoefs : Fin 61 → ℝ := ![(17850625/4194304), (-9062625/1048576), (18129475/2097152), (-4532385/1048576), (4464769/4194304), (823875/1048576), (-2784275/2097152), (1956565/2097152), (-560009/2097152), (2113/2097152), (-9062625/1048576), (19616675/2097152), (-10612875/2097152), (450747/1048576), (-148205/2097152), (1057/2097152), (-2784275/2097152), (1468025/1048576), (-1245331/2097152), (310269/2097152), (-4627/4194304), (1/4194304), (18129475/2097152), (-10612875/2097152), (10438807/4194304), (-103607/1048576), (5027/2097152), (-71/4194304), (1/16777216), (1956565/2097152), (-1245331/2097152), (43037/1048576), (-24459/4194304), (69/1048576), (-1/4194304), (-4532385/1048576), (450747/1048576), (-103607/1048576), (8459/1048576), (-481/4194304), (1/2097152), (-560009/2097152), (310269/2097152), (-24459/4194304), (275/2097152), (-3/4194304), (4464769/4194304), (-148205/2097152), (5027/2097152), (-481/4194304), (7/8388608), (2113/2097152), (-4627/4194304), (69/1048576), (-3/4194304), (1057/2097152), (-71/4194304), (1/2097152), (1/4194304), (-1/4194304), (1/16777216)]

def editMonomial (i : Fin 61) (z : Plane) : ℝ :=
  editCoefs i*z.1^(editPowers i).1*z.2^(editPowers i).2

set_option maxHeartbeats 1500000 in
theorem quartic_edit_expansion (z : Plane) :
    quarticEditCost z = ∑ i : Fin 61, editMonomial i z := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, editMonomial, editCoefs, editPowers,
    Matrix.cons_val_zero, Matrix.cons_val_succ, quarticEditCost, quarticEditX, quarticEditY, hermiteScalar]
  ring

theorem edit_monomial_integrable (i : Fin 61) : Integrable (editMonomial i) gaussian2 := by
  change Integrable _ ((gaussianReal 0 1).prod (gaussianReal 0 1))
  unfold editMonomial
  exact ((integrable_std_power _).const_mul _).mul_prod (integrable_std_power _)

theorem edit_integral_monomial (i : Fin 61) :
    (∫ z, editMonomial i z ∂gaussian2) = editCoefs i * stdMom (editPowers i).1 * stdMom (editPowers i).2 := by
  change (∫ z, editCoefs i*z.1^(editPowers i).1*z.2^(editPowers i).2
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = _
  rw [integral_prod_mul (fun x : ℝ => editCoefs i*x^(editPowers i).1) (fun y : ℝ => y^(editPowers i).2),
    integral_const_mul]
  rfl

set_option maxHeartbeats 1500000 in
theorem actual_quartic_edit_cost :
    (∫ z, quarticEditCost z ∂gaussian2) = (8330117/65536 : ℝ) := by
  simp_rw [quartic_edit_expansion]
  rw [integral_finset_sum _ (fun i _ => edit_monomial_integrable i)]
  simp_rw [edit_integral_monomial]
  have M0 : stdMom 0 = 1 := by exact stdMom_zero
  have M1 : stdMom 1 = 0 := by exact stdMom_one
  have M2 : stdMom 2 = 1 := by have H := stdMom_recurrence 0; norm_num [M0] at H; exact H
  have M3 : stdMom 3 = 0 := by have H := stdMom_recurrence 1; norm_num [M1] at H; exact H
  have M4 : stdMom 4 = 3 := by have H := stdMom_recurrence 2; norm_num [M2] at H; exact H
  have M5 : stdMom 5 = 0 := by have H := stdMom_recurrence 3; norm_num [M3] at H; exact H
  have M6 : stdMom 6 = 15 := by have H := stdMom_recurrence 4; norm_num [M4] at H; exact H
  have M7 : stdMom 7 = 0 := by have H := stdMom_recurrence 5; norm_num [M5] at H; exact H
  have M8 : stdMom 8 = 105 := by have H := stdMom_recurrence 6; norm_num [M6] at H; exact H
  have M9 : stdMom 9 = 0 := by have H := stdMom_recurrence 7; norm_num [M7] at H; exact H
  have M10 : stdMom 10 = 945 := by have H := stdMom_recurrence 8; norm_num [M8] at H; exact H
  have M11 : stdMom 11 = 0 := by have H := stdMom_recurrence 9; norm_num [M9] at H; exact H
  have M12 : stdMom 12 = 10395 := by have H := stdMom_recurrence 10; norm_num [M10] at H; exact H
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, editCoefs, editPowers, M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12]

#print axioms actual_quartic_edit_cost
end HermiteGap
