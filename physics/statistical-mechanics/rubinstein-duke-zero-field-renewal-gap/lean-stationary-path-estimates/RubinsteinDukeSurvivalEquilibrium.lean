import RubinsteinDukeSurvivalWorst

open Finset Matrix
open scoped BigOperators InnerProductSpace
namespace RubinsteinDuke

noncomputable def rdKilledPoissonLinear (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t):
    (RDOneMark n→ℝ)→ₗ[ℝ](RDOneMark n→ℝ) where
  toFun:=rdKilledPoisson n d t
  map_add':=rd_killed_poisson_add n d t hd ht
  map_smul':=rd_killed_poisson_smul n d t

noncomputable def rdOneMarkMeanSurvival (n:ℕ)(d t:ℝ):ℝ:=
  (∑ p:RDOneMark n,markWeight d p*rdOneMarkSurvival n d t p)/(∑ p:RDOneMark n,markWeight d p)

/-- Paper Eq. (8): the actual finite one-time Poisson survival averaged
against normalized reversible one-mark weights is at most exp(-b*t)
when b is the least negative-generator eigenvalue. The proof derives an
orthonormal real eigenbasis by the explicit sqrt-weight similarity and
expands the literal constant test; no spectral bound is assumed for the
Poisson kernel itself. -/
theorem rd_one_mark_equilibrium_survival_le_eigenmin (n:ℕ)(d t b:ℝ)(hd:0<d)(ht:0≤t)
    (hMin:∀ c,ValidMarkedEigenvalue n 1 d c→b≤c):
    rdOneMarkMeanSurvival n d t≤Real.exp (-b*t):=by
  classical
  let X:=RDOneMark n
  let L:=validMarkedGenerator n 1 d
  let w:X→ℝ:=markWeight d
  have hw:∀ p:X,0<w p:=markWeight_positive n 1 d hd
  let s:X→ℝ:=fun i=>Real.sqrt (w i)
  have hs (i:X):0<s i:=Real.sqrt_pos.2 (hw i)
  have hss (i:X):s i*s i=w i:=by rw [←pow_two];exact Real.sq_sqrt (hw i).le
  have hsym:∀ f g:X→ℝ,(∑ p,w p*f p*L g p)=∑ p,w p*L f p*g p:=
    actual_valid_marked_generator_weighted_selfadjoint n 1 d
  let A:Matrix X X ℝ:=fun i j=>s i*(-L (Pi.single j 1) i)/s j
  have hbal (i j:X):w i*L (Pi.single j 1) i=w j*L (Pi.single i 1) j:=by
    have H:=hsym (Pi.single i 1) (Pi.single j 1)
    have E1:(∑ p:X,w p*(Pi.single i (1:ℝ):X→ℝ) p*L (Pi.single j 1) p)=w i*L (Pi.single j 1) i:=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro q _ hq;simp [Pi.single_apply,hq]
      · simp
    have E2:(∑ p:X,w p*L (Pi.single i 1) p*(Pi.single j (1:ℝ):X→ℝ) p)=w j*L (Pi.single i 1) j:=by
      rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hq;simp [Pi.single_apply,hq]
      · simp
    rwa [E1,E2] at H
  have hA:A.IsHermitian:=by
    apply Matrix.IsHermitian.ext
    intro i j
    change s j*(-L (Pi.single i 1) j)/s i=s i*(-L (Pi.single j 1) i)/s j
    apply (div_eq_div_iff (hs i).ne' (hs j).ne').2
    calc
      _= -(w j*L (Pi.single i 1) j):=by rw [←hss j];ring
      _= -(w i*L (Pi.single j 1) i):=by rw [hbal]
      _=_:=by rw [←hss i];ring
  have hMul (v:X→ℝ):A *ᵥ (fun i=>s i*v i)=fun i=>s i*(-L v i):=by
    have hv:v=∑ j:X,v j • (Pi.single j (1:ℝ):X→ℝ):=by
      funext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ hj;simp [Pi.single_apply,Ne.symm hj]
      · simp
    have hLv:=congrArg L hv
    simp only [map_sum,map_smul] at hLv
    funext i
    have hl:L v i=∑ j,v j*L (Pi.single j 1) i:=by
      have H:=congrFun hLv i
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H
    change (∑ j,s i*(-L (Pi.single j 1) i)/s j*(s j*v j))=_
    rw [hl,←Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hs j).ne'] <;> ring
  let B:=hA.eigenvectorBasis
  let v:=fun j:X=>fun i:X=>B j i/s i
  have hvrep (j:X):(fun i=>s i*v j i)=⇑(B j):=by
    funext i
    change s i*(B j i/s i)=B j i
    field_simp [(hs i).ne']
  have hva (j:X):v j≠0:=by
    intro hz
    have hB:B j=0:=by
      ext i
      have H:=congrFun (hvrep j) i
      simp [hz] at H
      exact H.symm
    exact B.orthonormal.ne_zero j hB
  have he (j:X):∀ i:X,L (v j) i= -hA.eigenvalues j*v j i:=by
    intro i
    have H:=hMul (v j)
    rw [hvrep j,hA.mulVec_eigenvectorBasis j] at H
    have H':hA.eigenvalues j*B j i=s i*(-L (v j) i):=congrFun H i
    have hvI:s i*v j i=B j i:=congrFun (hvrep j) i
    rw [←hvI] at H'
    apply mul_left_cancel₀ (hs i).ne'
    linarith
  have hE (j:X):b≤hA.eigenvalues j:=hMin _ ⟨v j,hva j,he j⟩
  let u:EuclideanSpace ℝ X:=WithLp.toLp 2 s
  let a:X→ℝ:=fun j=>B.repr u j
  have hCoeff (j:X):a j=∑ i,w i*v j i:=by
    change B.repr u j=_
    rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i,s i*B j i)=_
    apply Finset.sum_congr rfl
    intro i _
    rw [←hss i]
    change s i*B j i=s i*s i*(B j i/s i)
    field_simp [(hs i).ne'] <;> ring
  let one:X→ℝ:=fun _=>1
  have hOne:one=∑ j:X,a j • v j:=by
    funext i
    have HH:=congrArg (WithLp.linearEquiv 2 ℝ (X→ℝ)) (B.sum_repr u)
    simp only [map_sum,map_smul] at HH
    have H:=congrFun HH i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
    change (∑ j,a j*B j i)=s i at H
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change 1=∑ j,a j*(B j i/s i)
    rw [show (∑ j:X,a j*(B j i/s i))=(∑ j,a j*B j i)/s i by
      rw [Finset.sum_div];apply Finset.sum_congr rfl;intro j _;ring, H,div_self (hs i).ne']
  let K:=rdKilledPoissonLinear n d t hd.le ht
  have hK:K one=∑ j:X,a j • (Real.exp (-hA.eigenvalues j*t) • v j):=by
    rw [hOne,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    exact congrArg (fun f:X→ℝ=>a j • f) (rd_killed_poisson_eigen n d t _ hd.le ht _ (he j))
  have hMass:(∑ i:X,w i)=∑ j:X,(a j)^2:=by
    calc
      _=∑ i:X,w i*one i:=by simp [one]
      _=∑ i:X,∑ j:X,a j*(w i*v j i):=by
        rw [hOne]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=∑ j:X,a j*(a j):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [←Finset.mul_sum,←hCoeff j]
      _=_:=by simp [pow_two]
  have hNum:(∑ i:X,w i*rdOneMarkSurvival n d t i)=∑ j:X,Real.exp (-hA.eigenvalues j*t)*(a j)^2:=by
    calc
      _=∑ i:X,w i*K one i:=rfl
      _=∑ i:X,∑ j:X,Real.exp (-hA.eigenvalues j*t)*a j*(w i*v j i):=by
        rw [hK]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=∑ j:X,Real.exp (-hA.eigenvalues j*t)*(a j)^2:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [←Finset.mul_sum,←hCoeff j,pow_two]
        ring
  have hW:0<∑ i:X,w i:=Finset.sum_pos' (fun i _=>(hw i).le) ⟨leftMarked n,mem_univ _,hw _⟩
  change (∑ i:X,w i*rdOneMarkSurvival n d t i)/(∑ i:X,w i)≤_
  apply (div_le_iff₀ hW).mpr
  rw [hNum,hMass,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith only [hE j,mul_nonneg (sub_nonneg.mpr (hE j)) ht])) (sq_nonneg _))

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_one_mark_equilibrium_survival_le_eigenmin
