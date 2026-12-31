import CDArcDegreeClear

open Polynomial
open scoped BigOperators
noncomputable section
namespace ChenDokovic

def arcDen : Polynomial ℝ := (1+X^2)^2
def arcNumerA : ArcPoly := C (C 2*X*(1+X^2))
def arcNumerB : ArcPoly := C (C 4*X*(1-X^2)) + C arcDen*X

theorem arcDen_bound : arcDen.natDegree ≤ 4 := by
  unfold arcDen
  apply natDegree_pow_le.trans
  have h : (1+X^2 : ℝ[X]).natDegree ≤ 2 := by
    apply (natDegree_add_le _ _).trans
    simp
  omega

theorem arcNumerA_bound : ArcBound 4 arcNumerA := by
  apply arcBound_mono (arcBound_C _)
  calc
    (C 2 * X * (1 + X ^ 2) : ℝ[X]).natDegree ≤
        (C 2 * X : ℝ[X]).natDegree + (1 + X ^ 2 : ℝ[X]).natDegree := natDegree_mul_le
    _ ≤ (C 2 : ℝ[X]).natDegree + (X : ℝ[X]).natDegree + max (1 : ℝ[X]).natDegree (X^2 : ℝ[X]).natDegree :=
      Nat.add_le_add natDegree_mul_le (natDegree_add_le _ _)
    _ ≤ 4 := by simp

theorem arcNumerB_bound : ArcBound 4 arcNumerB := by
  have h1 : ArcBound 4 (C (C 4 * X * (1-X^2)) : ArcPoly) := by
    apply arcBound_mono (arcBound_C _)
    calc
      (C 4 * X * (1 - X ^ 2) : ℝ[X]).natDegree ≤
          (C 4 * X : ℝ[X]).natDegree + (1 - X ^ 2 : ℝ[X]).natDegree := natDegree_mul_le
      _ ≤ (C 4 : ℝ[X]).natDegree + (X : ℝ[X]).natDegree + max (1 : ℝ[X]).natDegree (X^2 : ℝ[X]).natDegree :=
        Nat.add_le_add natDegree_mul_le (natDegree_sub_le _ _)
      _ ≤ 4 := by simp
  have h2 : ArcBound 4 (C arcDen * X : ArcPoly) := by
    simpa using arcBound_mul (arcBound_mono (arcBound_C arcDen) arcDen_bound) arcBound_X
  simpa [arcNumerB] using arcBound_add h1 h2

theorem arcDen_positive (u : ℝ) : 0 < arcDen.eval u := by
  simp [arcDen]; positivity

theorem arcNumerA_eval (u t : ℝ) :
    arcEval u t arcNumerA = arcDen.eval u * (2*u/(1+u^2)) := by
  have h : 1+u^2 ≠ 0 := by positivity
  have hC (B : Polynomial ℝ) : arcEval u t (C B) = B.eval u := by simp [arcEval]
  simp only [arcNumerA,hC,arcDen,eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_one]
  field_simp
  <;> ring

theorem arcNumerB_eval (u t : ℝ) :
    arcEval u t arcNumerB = arcDen.eval u * (4*u*(1-u^2)/(1+u^2)^2+t) := by
  have h : 1+u^2 ≠ 0 := by positivity
  have hC (B : Polynomial ℝ) : arcEval u t (C B) = B.eval u := by simp [arcEval]
  have hX : arcEval u t (X : ArcPoly) = t := by simp [arcEval]
  simp only [arcNumerB,map_add,map_mul,hC,hX,arcDen,eval_mul,eval_add,eval_C,eval_X,eval_pow,eval_one,eval_sub]
  field_simp
  <;> ring

def actualArcNumer (i : Fin 2) : ArcPoly := if i=0 then arcNumerA else arcNumerB
def actualArcValues (u t : ℝ) (i : Fin 2) : ℝ :=
  if i=0 then 2*u/(1+u^2) else 4*u*(1-u^2)/(1+u^2)^2+t

theorem actualArc_clear_bound (p : MvPolynomial (Fin 2) ℝ) :
    ArcBound (4*p.totalDegree) (clearArc arcDen actualArcNumer p) := by
  apply clearArc_bound _ _ _ 4 arcDen_bound
  intro i; fin_cases i <;> simp [actualArcNumer,arcNumerA_bound,arcNumerB_bound]

theorem actualArc_clear_eval (p : MvPolynomial (Fin 2) ℝ) (u t : ℝ) :
    arcEval u t (clearArc arcDen actualArcNumer p) =
      arcDen.eval u ^ p.totalDegree * MvPolynomial.eval (actualArcValues u t) p := by
  apply clearArc_eval
  intro i; fin_cases i
  · simpa [actualArcNumer,actualArcValues] using arcNumerA_eval u t
  · simpa [actualArcNumer,actualArcValues] using arcNumerB_eval u t

#print axioms actualArc_clear_bound
#print axioms actualArc_clear_eval
end ChenDokovic
