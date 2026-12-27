import ChasmanActualAngularField
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MvPolynomial
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

abbrev PlatePoly (d:ℕ):=MvPolynomial (Fin d) ℝ

def platePolyEuler {d:ℕ}(p:PlatePoly d):PlatePoly d:=∑i,X i*pderiv i p
def platePolyLaplace {d:ℕ}(p:PlatePoly d):PlatePoly d:=∑i,pderiv i (pderiv i p)
def platePolyRadiusSq (d:ℕ):PlatePoly d:=∑i,X i^2
def platePolyRot {d:ℕ}(p:PlatePoly d)(i j:Fin d):PlatePoly d:=
  X i*pderiv j p-X j*pderiv i p

lemma plate_pderiv_X_delta {d:ℕ}(i j:Fin d):
    pderiv j (X i:PlatePoly d)=C (actualDelta i j):=by
  by_cases h:i=j
  · subst i;simp [actualDelta]
  · rw [pderiv_X_of_ne h];simp [actualDelta,h]

lemma plate_pderiv_comm {d:ℕ}(i j:Fin d)(p:PlatePoly d):
    pderiv i (pderiv j p)=pderiv j (pderiv i p):=by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p k hp =>
    simp only [pderiv_mul,plate_pderiv_X_delta,pderiv_C, map_add,mul_zero,add_zero,hp]
    ring

lemma plate_poly_euler_mul {d:ℕ}(p q:PlatePoly d):
    platePolyEuler (p*q)=platePolyEuler p*q+p*platePolyEuler q:=by
  unfold platePolyEuler
  simp only [pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun i _=>by ring)
  · exact Finset.sum_congr rfl (fun i _=>by ring)

lemma plate_poly_euler_monomial {d:ℕ}(m:Fin d→₀ℕ)(a:ℝ):
    platePolyEuler (monomial m a)=((∑i,m i):ℝ)•(monomial m a:PlatePoly d):=by
  unfold platePolyEuler
  simp_rw [X_mul_pderiv_monomial,←Nat.cast_smul_eq_nsmul ℝ,←Finset.sum_smul]

lemma plate_poly_radius_eval {d:ℕ}(x:Fin d→ℝ):
    eval x (platePolyRadiusSq d)=(actualRadius x)^2:=by
  unfold platePolyRadiusSq
  simp [actual_radius_sq]

lemma plate_poly_eval_smooth {d:ℕ}(p:PlatePoly d):
    ContDiff ℝ (⊤:WithTop ℕ∞) (fun x:Fin d→ℝ=>eval x p):=by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const:ContDiff ℝ (⊤:WithTop ℕ∞) (fun _:Fin d→ℝ=>a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

lemma plate_poly_eval_line_deriv {d:ℕ}(p:PlatePoly d)(x:Fin d→ℝ)(j:Fin d):
    HasDerivAt (fun t=>eval (actualRadialCoordinate x j t) p) (eval x (pderiv j p)) 0:=by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have H:=hp.mul (actual_coordinate_deriv x i j)
    simpa only [map_mul,eval_X,actual_radial_coordinate_zero,pderiv_mul,plate_pderiv_X_delta,map_add,eval_C,mul_comm] using H

lemma plate_poly_eval_partial {d:ℕ}(p:PlatePoly d)(x:Fin d→ℝ)(j:Fin d):
    platePartial (fun y=>eval y p) j x=eval x (pderiv j p):=by
  have hF:HasFDerivAt (fun y:Fin d→ℝ=>eval y p) (fderiv ℝ (fun y:Fin d→ℝ=>eval y p) x) x:=
    ((plate_poly_eval_smooth p).differentiable (by norm_num) x).hasFDerivAt
  have hC:HasDerivAt (fun t:ℝ=>actualRadialCoordinate x j t) (fun i=>actualDelta i j) 0:=
    (hasDerivAt_pi).2 (fun i=>actual_coordinate_deriv x i j)
  have hF':HasFDerivAt (fun y:Fin d→ℝ=>eval y p) (fderiv ℝ (fun y:Fin d→ℝ=>eval y p) x) (actualRadialCoordinate x j 0):=by rw [actual_radial_coordinate_zero];exact hF
  have H:=hF'.comp_hasDerivAt 0 hC
  exact H.unique (plate_poly_eval_line_deriv p x j)

#print axioms plate_pderiv_comm
#print axioms plate_poly_euler_monomial
#print axioms plate_poly_eval_partial
end
end ChasmanFreePlate
