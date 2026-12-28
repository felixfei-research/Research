import RubinsteinDukeStationarySpanLimit
open Finset Matrix
open scoped BigOperators InnerProductSpace
namespace RubinsteinDuke

/-- Every actual finite one-mark test is a linear combination of
generator eigenfunctions. Derives the physical weighted similarity,
not a presumed semigroup. -/
theorem rd_actual_one_mark_eigen_expansion (n:ℕ)(d:ℝ)(hd:0<d)(f:RDOneMark n→ℝ):
    ∃ (b:RDOneMark n→ℝ)(v:RDOneMark n→RDOneMark n→ℝ)(a:RDOneMark n→ℝ),
      (∀ j i,validMarkedGenerator n 1 d (v j) i= -b j*v j i) ∧
      f=∑ j:RDOneMark n,a j • v j:=by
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
  let u:EuclideanSpace ℝ X:=WithLp.toLp 2 (fun i=>s i*f i)
  let a:X→ℝ:=fun j=>B.repr u j
  refine ⟨hA.eigenvalues,v,a,he,?_⟩
  funext i
  have HH:=congrArg (WithLp.linearEquiv 2 ℝ (X→ℝ)) (B.sum_repr u)
  simp only [map_sum,map_smul] at HH
  have H:=congrFun HH i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  change (∑ j,a j*B j i)=s i*f i at H
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change f i=∑ j,a j*(B j i/s i)
  rw [show (∑ j:X,a j*(B j i/s i))=(∑ j,a j*B j i)/s i by
    rw [Finset.sum_div];apply Finset.sum_congr rfl;intro j _;ring,H]
  field_simp [(hs i).ne']

/-- True finite killed Poisson law has the semigroup property, by the
native eigenfunction expansion and the verified Poisson evaluation on
each actual generator eigenfunction. -/
theorem rd_killed_poisson_semigroup (n:ℕ)(d s t:ℝ)(hd:0<d)(hs:0≤s)(ht:0≤t)
    (f:RDOneMark n→ℝ):
    rdKilledPoisson n d (s+t) f=rdKilledPoisson n d s (rdKilledPoisson n d t f):=by
  obtain ⟨b,v,a,he,hf⟩:=rd_actual_one_mark_eigen_expansion n d hd f
  let Ks:=rdKilledPoissonLinear n d s hd.le hs
  let Kt:=rdKilledPoissonLinear n d t hd.le ht
  let Kst:=rdKilledPoissonLinear n d (s+t) hd.le (add_nonneg hs ht)
  change Kst f=Ks (Kt f)
  rw [hf,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,map_smul]
  have Hs:Ks (v j)=Real.exp (-b j*s) • v j:=rd_killed_poisson_eigen n d s _ hd.le hs _ (he j)
  have Ht:Kt (v j)=Real.exp (-b j*t) • v j:=rd_killed_poisson_eigen n d t _ hd.le ht _ (he j)
  have Hst:Kst (v j)=Real.exp (-b j*(s+t)) • v j:=rd_killed_poisson_eigen n d (s+t) _ hd.le (add_nonneg hs ht) _ (he j)
  rw [Hst,Ht,map_smul,Hs,smul_smul]
  rw [show -b j*(s+t)=(-b j*t)+(-b j*s) by ring,Real.exp_add]
  rw [smul_smul,smul_smul,mul_assoc]


end RubinsteinDuke
#print axioms RubinsteinDuke.rd_actual_one_mark_eigen_expansion
#print axioms RubinsteinDuke.rd_killed_poisson_semigroup
