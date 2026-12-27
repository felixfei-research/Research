import ChasmanHarmonicRadialAlgebra

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MvPolynomial Finsupp
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

structure PlateHarmonicTerm (d:ℕ) where
  k:ℕ
  l:ℕ
  h:PlatePoly d
  hom:PlateHomogeneous d l h
  harmonic:platePolyLaplace h=0

namespace PlateHarmonicTerm

def degree {d:ℕ}(T:PlateHarmonicTerm d):ℕ:=2*T.k+T.l
def value {d:ℕ}(T:PlateHarmonicTerm d):PlatePoly d:=(platePolyRadiusSq d)^T.k*T.h
def coefficient {d:ℕ}(T:PlateHarmonicTerm d):ℝ:=2*((T.k:ℝ)+1)*(2*(T.l:ℝ)+(d:ℝ)+2*(T.k:ℝ))

lemma value_hom {d:ℕ}(T:PlateHarmonicTerm d):PlateHomogeneous d T.degree T.value:=
  ((PlateHomogeneous.radius_sq d).pow T.k).mul T.hom

lemma coefficient_pos {d:ℕ}(hd:0<d)(T:PlateHarmonicTerm d):0<T.coefficient:=by
  unfold coefficient
  have hdp:0<(d:ℝ):=by exact_mod_cast hd
  positivity

def raise {d:ℕ}(T:PlateHarmonicTerm d):PlateHarmonicTerm d where
  k:=T.k+1
  l:=T.l
  h:=C T.coefficient⁻¹*T.h
  hom:=T.hom.scalar _
  harmonic:=by rw [plate_poly_laplace_scalar,T.harmonic,mul_zero]

lemma raise_degree {d:ℕ}(T:PlateHarmonicTerm d):T.raise.degree=T.degree+2:=by
  change 2*(T.k+1)+T.l=2*T.k+T.l+2
  omega

lemma raise_laplace {d:ℕ}(hd:0<d)(T:PlateHarmonicTerm d):
    platePolyLaplace T.raise.value=T.value:=by
  unfold raise value
  let r:=platePolyRadiusSq d
  change platePolyLaplace (r^(T.k+1)*(C T.coefficient⁻¹*T.h))=r^T.k*T.h
  have E:r^(T.k+1)*(C T.coefficient⁻¹*T.h)=C T.coefficient⁻¹*(r^(T.k+1)*T.h):=by ring
  rw [E,plate_poly_laplace_scalar,plate_poly_laplace_radial_harmonic T.hom T.harmonic T.k]
  change C T.coefficient⁻¹*(C T.coefficient*(r^T.k*T.h))=_
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (T.coefficient_pos hd).ne',map_one,one_mul]

end PlateHarmonicTerm

def plateHarmonicSum {d:ℕ}(L:List (PlateHarmonicTerm d)):PlatePoly d:=
  (L.map PlateHarmonicTerm.value).sum

lemma plate_harmonic_sum_hom {d n:ℕ}(L:List (PlateHarmonicTerm d))
    (h:∀T∈L,T.degree=n):PlateHomogeneous d n (plateHarmonicSum L):=by
  induction L with
  | nil =>exact .zero
  | cons t L IH=>
    change PlateHomogeneous d n (t.value+plateHarmonicSum L)
    exact .add ((h t (by simp)) ▸ t.value_hom) (IH (fun T hT=>h T (by simp [hT])))

lemma plate_harmonic_sum_raise_laplace {d:ℕ}(hd:0<d)(L:List (PlateHarmonicTerm d)):
    platePolyLaplace (plateHarmonicSum (L.map PlateHarmonicTerm.raise))=plateHarmonicSum L:=by
  induction L with
  | nil =>simp [plateHarmonicSum,platePolyLaplace]
  | cons t L IH =>
    change platePolyLaplace (t.raise.value+plateHarmonicSum (L.map PlateHarmonicTerm.raise))=
      t.value+plateHarmonicSum L
    rw [plate_poly_laplace_add,PlateHarmonicTerm.raise_laplace hd,IH]

lemma plate_harmonic_trivial {d n:ℕ}{p:PlatePoly d}(hp:PlateHomogeneous d n p)
    (hH:platePolyLaplace p=0):
    ∃L:List (PlateHarmonicTerm d),(∀T∈L,T.degree=n)∧plateHarmonicSum L=p:=by
  let t:PlateHarmonicTerm d:=⟨0,n,p,hp,hH⟩
  refine ⟨[t],?_,?_⟩
  · intro T hT
    have E:T=t:=by simpa using hT
    rw [E];simp [t,PlateHarmonicTerm.degree]
  · simp [plateHarmonicSum,t,PlateHarmonicTerm.value]

/-- The genuine finite Fischer decomposition by homogeneous degree.
Every term is a radial power times an actual harmonic polynomial. -/
theorem plate_homogeneous_harmonic_decomposition {d:ℕ}(hd:0<d)(n:ℕ)(p:PlatePoly d)
    (hp:PlateHomogeneous d n p):
    ∃L:List (PlateHarmonicTerm d),(∀T∈L,T.degree=n)∧plateHarmonicSum L=p:=by
  induction n using Nat.strong_induction_on generalizing p with
  | h n IH =>
    rcases n with _|n
    · exact plate_harmonic_trivial hp hp.laplace_zero
    rcases n with _|n
    · exact plate_harmonic_trivial hp hp.laplace_one
    have hL:PlateHomogeneous d n (platePolyLaplace p):=hp.laplace_succ_succ
    obtain ⟨L,hLd,hL⟩:=IH n (by omega) (platePolyLaplace p) hL
    let Q:=L.map PlateHarmonicTerm.raise
    have Qd:∀T∈Q,T.degree=n+2:=by
      intro T hT
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hT
      rw [PlateHarmonicTerm.raise_degree,hLd t ht]
    let q:=plateHarmonicSum Q
    have hq:PlateHomogeneous d (n+2) q:=plate_harmonic_sum_hom Q Qd
    have hqL:platePolyLaplace q=platePolyLaplace p:=(plate_harmonic_sum_raise_laplace hd L).trans hL
    let t:PlateHarmonicTerm d:=⟨0,n+2,p-q,hp.sub hq,by rw [plate_poly_laplace_sub,hqL,sub_self]⟩
    refine ⟨t::Q,?_,?_⟩
    · intro T hT
      rcases List.mem_cons.mp hT with rfl|hT
      · simp [t,PlateHarmonicTerm.degree]
      · exact Qd T hT
    · change t.value+q=p
      simp [t,PlateHarmonicTerm.value]

/-- Every multivariate polynomial is a finite sum of genuine harmonic
homogeneous polynomials multiplied by radial powers. No assumed
spherical harmonic completeness enters. -/
theorem plate_poly_harmonic_decomposition {d:ℕ}(hd:0<d)(p:PlatePoly d):
    ∃L:List (PlateHarmonicTerm d),plateHarmonicSum L=p:=by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    obtain ⟨L,_,h⟩:=plate_homogeneous_harmonic_decomposition hd (∑i,m i) _ (PlateHomogeneous.monomial m a rfl)
    exact ⟨L,h⟩
  | add p q hp hq =>
    obtain ⟨L,hL⟩:=hp
    obtain ⟨K,hK⟩:=hq
    exact ⟨L++K,by simp [plateHarmonicSum,List.sum_append,←hL,←hK]⟩

#print axioms PlateHarmonicTerm.raise_laplace
#print axioms plate_homogeneous_harmonic_decomposition
#print axioms plate_poly_harmonic_decomposition
end
end ChasmanFreePlate
