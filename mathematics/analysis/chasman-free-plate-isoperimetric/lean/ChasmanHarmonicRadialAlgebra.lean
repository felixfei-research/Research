import ChasmanHomogeneousPolynomial

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MvPolynomial Finsupp
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_poly_pderiv_radius {d:ℕ}(i:Fin d):
    pderiv i (platePolyRadiusSq d)=2*X i:=by
  unfold platePolyRadiusSq
  simp only [map_sum,pderiv_pow,plate_pderiv_X_delta]
  have E(j:Fin d):(2:PlatePoly d)*X j^(2-1)*C (actualDelta j i)=if j=i then 2*X i else 0:=by
    by_cases h:j=i
    · subst j;simp [actualDelta]
    · simp [actualDelta,h]
  calc
    _=∑j:Fin d,if j=i then 2*X i else 0:=Finset.sum_congr rfl (fun j _=>E j)
    _=_:=by simp [Finset.sum_ite_eq']

lemma plate_poly_laplace_radius_product {d:ℕ}(p:PlatePoly d):
    platePolyLaplace (platePolyRadiusSq d*p)=platePolyRadiusSq d*platePolyLaplace p+
      4*platePolyEuler p+C (2*(d:ℝ))*p:=by
  let r:=platePolyRadiusSq d
  have E(i:Fin d):pderiv i (pderiv i (r*p))=
    r*pderiv i (pderiv i p)+4*(X i*pderiv i p)+2*p:=by
    change pderiv i (pderiv i (platePolyRadiusSq d*p))=_
    simp only [pderiv_mul,plate_poly_pderiv_radius,map_add,pderiv_C,pderiv_X_self]
    have H:pderiv i (2:PlatePoly d)=0:=by rw [show (2:PlatePoly d)=C (2:ℝ) from (map_ofNat C 2).symm,pderiv_C]
    rw [H]
    ring
  unfold platePolyLaplace platePolyEuler
  have EQ:(∑i,pderiv i (pderiv i (platePolyRadiusSq d*p)))=
    ∑i,(r*pderiv i (pderiv i p)+4*(X i*pderiv i p)+2*p):=Finset.sum_congr rfl (fun i _=>E i)
  rw [EQ]
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  congr 1
  change (2:PlatePoly d)*(∑_:Fin d,p)=C (2*(d:ℝ))*p
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,map_mul,map_natCast]
  rw [←show (2:PlatePoly d)=C (2:ℝ) from (map_ofNat C 2).symm]
  ring

lemma plate_poly_laplace_add {d:ℕ}(p q:PlatePoly d):
    platePolyLaplace (p+q)=platePolyLaplace p+platePolyLaplace q:=by
  unfold platePolyLaplace;simp only [map_add,Finset.sum_add_distrib]

lemma plate_poly_laplace_scalar {d:ℕ}(a:ℝ)(p:PlatePoly d):
    platePolyLaplace (C a*p)=C a*platePolyLaplace p:=by
  unfold platePolyLaplace;simp only [pderiv_C_mul,←Finset.mul_sum]

lemma plate_poly_laplace_sub {d:ℕ}(p q:PlatePoly d):
    platePolyLaplace (p-q)=platePolyLaplace p-platePolyLaplace q:=by
  unfold platePolyLaplace;simp only [map_sub,Finset.sum_sub_distrib]

/-- Laplacian of the explicit radial powers multiplying a homogeneous
harmonic polynomial. The nonzero coefficient is exact. -/
theorem plate_poly_laplace_radial_harmonic {d l:ℕ}{p:PlatePoly d}
    (hp:PlateHomogeneous d l p)(hH:platePolyLaplace p=0)(k:ℕ):
    platePolyLaplace ((platePolyRadiusSq d)^(k+1)*p)=
      C (2*((k:ℝ)+1)*(2*(l:ℝ)+(d:ℝ)+2*(k:ℝ)))*((platePolyRadiusSq d)^k*p):=by
  let r:=platePolyRadiusSq d
  induction k with
  | zero =>
    simp only [zero_add,Nat.cast_zero,one_mul,pow_zero,pow_one,mul_zero,add_zero]
    rw [plate_poly_laplace_radius_product,hH,hp.euler,mul_zero,zero_add]
    rw [←mul_assoc,←add_mul]
    congr 1
    have E:(4:PlatePoly d)=C (4:ℝ):=(map_ofNat C 4).symm
    rw [E,←map_mul,←map_add];congr 1;ring
  | succ k IH =>
    have hP:PlateHomogeneous d (2*(k+1)+l) (r^(k+1)*p):=
      ((PlateHomogeneous.radius_sq d).pow (k+1)).mul hp
    have hEu:=hP.euler
    change platePolyLaplace (r^(k+1+1)*p)=C _*(r^(k+1)*p)
    rw [pow_succ,mul_comm (r^(k+1)) r,mul_assoc]
    rw [plate_poly_laplace_radius_product,IH,hEu]
    change r*(C (2*((k:ℝ)+1)*(2*(l:ℝ)+(d:ℝ)+2*(k:ℝ)))*(r^k*p))+
      4*(C ((2*(k+1)+l:ℕ):ℝ)*(r^(k+1)*p))+
      C (2*(d:ℝ))*(r^(k+1)*p)=_
    have E:r*(C (2*((k:ℝ)+1)*(2*(l:ℝ)+(d:ℝ)+2*(k:ℝ)))*(r^k*p))=
      C (2*((k:ℝ)+1)*(2*(l:ℝ)+(d:ℝ)+2*(k:ℝ)))*(r^(k+1)*p):=by rw [pow_succ];ring
    rw [E]
    let Q:=r^(k+1)*p
    let a:ℝ:=2*((k:ℝ)+1)*(2*(l:ℝ)+(d:ℝ)+2*(k:ℝ))
    let b:ℝ:=((2*(k+1)+l:ℕ):ℝ)
    let c:ℝ:=2*(d:ℝ)
    change C a*Q+4*(C b*Q)+C c*Q=_
    calc
      _=(C a+4*C b+C c)*Q:=by ring
      _=C (a+4*b+c)*Q:=by rw [show (4:PlatePoly d)=C (4:ℝ) from (map_ofNat C 4).symm,←map_mul,←map_add,←map_add]
      _=_:=by dsimp [a,b,c,Q];push_cast;congr 2;ring

#print axioms plate_poly_laplace_radius_product
#print axioms plate_poly_laplace_radial_harmonic
end
end ChasmanFreePlate
