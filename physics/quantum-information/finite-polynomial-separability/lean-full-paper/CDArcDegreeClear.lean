import CDArcDegreeAlgebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

open Polynomial
open scoped BigOperators
noncomputable section
namespace ChenDokovic

abbrev ArcPoly := Polynomial (Polynomial ℝ)

def clearArc {I : Type*} (D : Polynomial ℝ) (N : I → ArcPoly)
    (p : MvPolynomial I ℝ) : ArcPoly :=
  ∑ m ∈ p.support,
    C (C (MvPolynomial.coeff m p)) * (C D)^(p.totalDegree-m.sum (fun _ e=>e)) *
      m.prod (fun i e => (N i)^e)

theorem arcBound_prodFinsupp {I : Type*} (m : I →₀ ℕ)
    (N : I → ArcPoly) (n : ℕ) (hN : ∀ i, ArcBound n (N i)) :
    ArcBound (n * m.sum (fun _ e=>e)) (m.prod (fun i e => (N i)^e)) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction m.support using Finset.induction_on with
  | empty => simpa using arcBound_one
  | insert j J hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,Nat.mul_add]
      exact arcBound_mul (arcBound_pow (hN j) (m j)) ih

theorem clearArc_bound {I : Type*} (D : Polynomial ℝ) (N : I → ArcPoly)
    (p : MvPolynomial I ℝ) (n : ℕ) (hD : D.natDegree ≤ n)
    (hN : ∀ i, ArcBound n (N i)) : ArcBound (n*p.totalDegree) (clearArc D N p) := by
  classical
  unfold clearArc
  apply arcBound_sum
  intro m hm
  have ht := MvPolynomial.le_totalDegree hm
  have hc : ArcBound 0 (C (C (MvPolynomial.coeff m p)) : ArcPoly) := by simpa using arcBound_C (C (MvPolynomial.coeff m p))
  have hD' := arcBound_mono (arcBound_C D) hD
  have h := arcBound_mul (arcBound_mul hc (arcBound_pow hD' (p.totalDegree-m.sum (fun _ e=>e))))
    (arcBound_prodFinsupp m N n hN)
  simpa [← Nat.mul_add,Nat.sub_add_cancel ht] using h

def arcEval (u t : ℝ) : ArcPoly →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom u) t

theorem clearArc_eval {I : Type*} (D : Polynomial ℝ) (N : I → ArcPoly)
    (p : MvPolynomial I ℝ) (u t : ℝ) (F : I → ℝ)
    (hN : ∀ i, arcEval u t (N i) = D.eval u * F i) :
    arcEval u t (clearArc D N p) = D.eval u ^ p.totalDegree * MvPolynomial.eval F p := by
  classical
  rw [clearArc,map_sum]
  conv_rhs => arg 2; rw [p.as_sum,map_sum]
  simp only [MvPolynomial.eval_monomial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have ht := MvPolynomial.le_totalDegree hm
  have he (q : Polynomial ℝ) : arcEval u t (C q) = q.eval u := by simp [arcEval]
  simp only [map_mul,map_pow,he,eval_C]
  unfold Finsupp.prod Finsupp.sum
  rw [map_prod]
  simp_rw [map_pow,hN,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, mul_assoc (MvPolynomial.coeff m p), ← pow_add]
  change (∑ x ∈ m.support, m x) ≤ p.totalDegree at ht
  rw [Nat.sub_add_cancel ht]
  ring

#print axioms clearArc_bound
#print axioms clearArc_eval
end ChenDokovic
