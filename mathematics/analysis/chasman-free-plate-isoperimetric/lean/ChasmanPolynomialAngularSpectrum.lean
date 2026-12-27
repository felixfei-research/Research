import ChasmanHarmonicPolynomialDecomposition

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MvPolynomial Finsupp
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

def platePolyCasimir {d:ℕ}(p:PlatePoly d):PlatePoly d:=
  ∑i,∑j,platePolyRot (platePolyRot p i j) i j

lemma plate_poly_rot_square {d:ℕ}(p:PlatePoly d)(i j:Fin d):
    platePolyRot (platePolyRot p i j) i j=
      X i^2*pderiv j (pderiv j p)+X j^2*pderiv i (pderiv i p)-
      2*(X i*X j*pderiv i (pderiv j p))-X i*pderiv i p-X j*pderiv j p+
      (if i=j then 2*(X i*pderiv i p) else 0):=by
  by_cases h:i=j
  · subst j
    simp only [platePolyRot,sub_self,map_zero,mul_zero,if_true]
    ring
  · unfold platePolyRot
    simp only [map_sub,pderiv_mul,pderiv_X_self,pderiv_X_of_ne h,pderiv_X_of_ne (Ne.symm h),
      zero_mul,zero_add,one_mul,if_neg h]
    rw [plate_pderiv_comm j i]
    ring

lemma plate_poly_rot_radius_zero {d:ℕ}(i j:Fin d):
    platePolyRot (platePolyRadiusSq d) i j=0:=by
  unfold platePolyRot
  rw [plate_poly_pderiv_radius,plate_poly_pderiv_radius]
  ring

lemma plate_poly_rot_radial_mul {d:ℕ}(p:PlatePoly d)(k:ℕ)(i j:Fin d):
    platePolyRot ((platePolyRadiusSq d)^k*p) i j=(platePolyRadiusSq d)^k*platePolyRot p i j:=by
  unfold platePolyRot
  simp only [pderiv_mul,pderiv_pow,plate_poly_pderiv_radius]
  ring

lemma plate_poly_casimir_radial_mul {d:ℕ}(p:PlatePoly d)(k:ℕ):
    platePolyCasimir ((platePolyRadiusSq d)^k*p)=(platePolyRadiusSq d)^k*platePolyCasimir p:=by
  unfold platePolyCasimir
  simp_rw [plate_poly_rot_radial_mul,←Finset.mul_sum]

/-- Exact polynomial angular Laplacian eigenvalue on every homogeneous
harmonic polynomial; no postulated spherical eigenvalue enters. -/
theorem plate_poly_harmonic_angular_eigen {d n:ℕ}{p:PlatePoly d}
    (hp:PlateHomogeneous d n p)(hH:platePolyLaplace p=0):
    platePolyCasimir p= -C (2*(n:ℝ)*((n:ℝ)+(d:ℝ)-2))*p:=by
  rcases n with _|n
  · have H(i j:Fin d):platePolyRot p i j=0:=by
      unfold platePolyRot;rw [hp.pderiv_zero i,hp.pderiv_zero j,mul_zero,mul_zero,sub_self]
    unfold platePolyCasimir
    simp only [H]
    simp [platePolyRot]
  have hE:platePolyEuler p=C ((n+1:ℕ):ℝ)*p:=hp.euler
  let E:=platePolyEuler p
  let r:=platePolyRadiusSq d
  let D:=platePolyLaplace p
  have A:(∑i,∑j,X i^2*pderiv j (pderiv j p))=r*D:=by
    unfold r D platePolyRadiusSq platePolyLaplace
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  have B:(∑i,∑j,X j^2*pderiv i (pderiv i p))=r*D:=by
    rw [Finset.sum_comm, A]
  have K:(∑i,∑j,X i*X j*pderiv i (pderiv j p))=C (n:ℝ)*E:=by
    rw [Finset.sum_comm]
    have H(j:Fin d):(∑i,X i*X j*pderiv i (pderiv j p))=X j*platePolyEuler (pderiv j p):=by
      unfold platePolyEuler
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    simp_rw [H,(fun j=>(hp.pderiv_succ j).euler)]
    unfold E platePolyEuler
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have M:(∑i,∑_:Fin d,X i*pderiv i p)=C (d:ℝ)*E:=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,map_natCast]
    unfold E platePolyEuler
    rw [Finset.mul_sum]
  have N:(∑_:Fin d,∑j,X j*pderiv j p)=C (d:ℝ)*E:=by
    simp [E,platePolyEuler,nsmul_eq_mul]
  have T:(∑i,∑j,if i=j then 2*(X i*pderiv i p) else 0)=2*E:=by
    unfold E platePolyEuler
    have HH(i:Fin d):(∑j,if i=j then 2*(X i*pderiv i p) else 0)=2*(X i*pderiv i p):=by
      simp [Finset.sum_ite_eq]
    simp_rw [HH,←Finset.mul_sum]
  unfold platePolyCasimir
  have E0:(∑i,∑j,platePolyRot (platePolyRot p i j) i j)=
    ∑i,∑j,(X i^2*pderiv j (pderiv j p)+X j^2*pderiv i (pderiv i p)-
      2*(X i*X j*pderiv i (pderiv j p))-X i*pderiv i p-X j*pderiv j p+
      (if i=j then 2*(X i*pderiv i p) else 0)):=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>plate_poly_rot_square p i j))
  rw [E0]
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have K2:(∑i,∑j,2*(X i*X j*pderiv i (pderiv j p)))=2*C (n:ℝ)*E:=by
    simp_rw [←Finset.mul_sum]
    rw [K]
    ring
  rw [A,B,K2,M,N,T]
  change r*D+r*D-2*C (n:ℝ)*E-C (d:ℝ)*E-C (d:ℝ)*E+2*E=_
  rw [show D=0 from hH,mul_zero,zero_add,show E=C ((n+1:ℕ):ℝ)*p from hE]
  have H2:(2:PlatePoly d)=C (2:ℝ):=(map_ofNat C 2).symm
  rw [H2]
  simp only [map_mul,map_add,map_sub,map_natCast,←H2,Nat.cast_succ,map_one]
  ring

theorem plate_harmonic_term_angular_eigen {d:ℕ}(T:PlateHarmonicTerm d):
    platePolyCasimir T.value= -C (2*(T.l:ℝ)*((T.l:ℝ)+(d:ℝ)-2))*T.value:=by
  unfold PlateHarmonicTerm.value
  rw [plate_poly_casimir_radial_mul,plate_poly_harmonic_angular_eigen T.hom T.harmonic]
  ring

#print axioms plate_poly_rot_square
#print axioms plate_poly_harmonic_angular_eigen
#print axioms plate_harmonic_term_angular_eigen
end
end ChasmanFreePlate
