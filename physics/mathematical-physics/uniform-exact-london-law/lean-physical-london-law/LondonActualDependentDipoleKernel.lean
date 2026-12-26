import LondonActualTensorFockEquivalence
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

lemma london_dependent_dipole_pull (d:(Σs:S,I s)→Fin 3→ℝ)(p:(Σs:S,I s)→ℝ)(a:S×Fin 3):
    londonModeDipolePull (fun i:Σs:S,I s=>i.1) d p a=
      ∑i:I a.1,p ⟨a.1,i⟩*d ⟨a.1,i⟩ a.2:=by
  unfold londonModeDipolePull
  rw [Finset.sum_filter,Fintype.sum_sigma]
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro t _ h
    simp [h]
  · simp

/-- The actual physical transition matrix on arbitrary heterogeneous
finite Galerkin populations, with no dummy modes, obeys the same
dimension-independent geometric operator bound. -/
theorem actual_london_dependent_dipole_kernel
    (u:(s:S)→Option (I s)→Lp ℝ 2 μ)(hOrtho:∀s r t,⟪u s r,u s t⟫_ℝ=if r=t then 1 else 0)
    (χ:S×Fin 3→E→ℝ)(hχ:∀a,Measurable (χ a))(ell:S→ℝ)(hEll:∀s,0≤ell s)
    (hB:∀a x,|χ a x|≤ell a.1)(w:S→ℝ)(hw:∀s,0≤w s){σ C:ℝ}
    (hσ0:0≤σ)(hσ:∀s,w s*(ell s)^2≤σ)(hC:0≤C)
    (T:S×Fin 3→S×Fin 3→ℝ)(hZero:∀a b:S×Fin 3,a.1=b.1→T a b=0)
    (hSym:∀a b,T a b=T b a)
    (hT:∀p q,|tensorPair T p q|≤C*Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) p)*
      Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) q)):
    let home:=fun i:Σs:S,I s=>i.1
    let d:=fun (i:Σs:S,I s) k=>londonPhysicalCoordinateMatrix μ (u i.1) (χ (i.1,k)) (hχ _) (hEll _) (hB _) (some i.2) none
    let K:=londonModeDipoleKernel home T d
    (∀i j,home i=home j→K i j=0) ∧ (∀i j,K i j=K j i) ∧
      (∀p q,|tensorPair K p q|≤3*C*σ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q)):=by
  intro home d K
  have hPull(p:(Σs:S,I s)→ℝ):weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d p)≤3*σ*euclidSq p:=by
    let f:=fun s:S=>∑i:I s,p ⟨s,i⟩•u s (some i)
    have hF(s:S):‖f s‖^2=∑i:I s,(p ⟨s,i⟩)^2:=by
      rw [←real_inner_self_eq_norm_sq]
      unfold f
      rw [sum_inner]
      apply Finset.sum_congr rfl;intro i _
      rw [real_inner_smul_left,inner_sum,Finset.mul_sum]
      simp_rw [real_inner_smul_right,hOrtho]
      simp only [Option.some.injEq]
      rw [show (∑j:I s,p ⟨s,i⟩*(p ⟨s,j⟩*(if i=j then 1 else 0)))=
        ∑j:I s,if i=j then p ⟨s,i⟩*p ⟨s,j⟩ else 0 by
          apply Finset.sum_congr rfl;intro j _;split <;> ring]
      simp [Finset.sum_ite_eq,pow_two]
    let X:=fun a:S×Fin 3=>londonBoundedScalarL2 μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)
    have hX(a:S×Fin 3):‖X a‖≤ell a.1:=by
      have H:=london_bounded_scalar_l2_norm μ (χ a) (hχ a) (hEll a.1) (hB a) (u a.1 none)
      have Hn:‖u a.1 none‖=1:=by
        have H:=hOrtho a.1 none none
        rw [if_pos rfl,real_inner_self_eq_norm_sq] at H
        nlinarith [norm_nonneg (u a.1 none)]
      exact H.trans_eq (by rw [Hn,mul_one])
    have hP(a:S×Fin 3):londonModeDipolePull home d p a=⟪f a.1,X a⟫_ℝ:=by
      rw [london_dependent_dipole_pull I]
      unfold f
      rw [sum_inner]
      apply Finset.sum_congr rfl;intro i _
      rw [real_inner_smul_left]
      rfl
    have hPoint(a:S×Fin 3):w a.1*(londonModeDipolePull home d p a)^2≤σ*‖f a.1‖^2:=by
      rw [hP]
      have H:=abs_real_inner_le_norm (f a.1) (X a)
      have Hr:|⟪f a.1,X a⟫_ℝ|≤ell a.1*‖f a.1‖:=
        H.trans ((mul_le_mul_of_nonneg_left (hX a) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have H2:=pow_le_pow_left₀ (abs_nonneg _) Hr 2
      rw [sq_abs,mul_pow] at H2
      calc
        _≤w a.1*(ell a.1^2*‖f a.1‖^2):=mul_le_mul_of_nonneg_left H2 (hw _)
        _=(w a.1*ell a.1^2)*‖f a.1‖^2:=by ring
        _≤_:=mul_le_mul_of_nonneg_right (hσ _) (sq_nonneg _)
    unfold weightedSq
    calc
      _≤∑a:S×Fin 3,σ*‖f a.1‖^2:=Finset.sum_le_sum (fun a _=>hPoint a)
      _=3*σ*euclidSq p:=by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        simp only [hF]
        change (∑s:S,3*(σ*∑i:I s,p ⟨s,i⟩^2))=_
        simp_rw [←mul_assoc,←Finset.mul_sum]
        unfold euclidSq
        rw [Fintype.sum_sigma]
  refine ⟨?_,?_,?_⟩
  · intro i j h
    unfold K londonModeDipoleKernel
    have H(k l:Fin 3):T (home i,k) (home j,l)=0:=hZero (home i,k) (home j,l) h
    simp only [H,mul_zero,zero_mul,Finset.sum_const_zero]
  · intro i j
    unfold K londonModeDipoleKernel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    rw [hSym (home i,l) (home j,k)]
    ring
  · intro p q
    unfold K
    rw [london_mode_dipole_pullback]
    have hp:=hPull p
    have hq:=hPull q
    have hLim(p:(Σs:S,I s)→ℝ):Real.sqrt (3*σ*euclidSq p)=Real.sqrt (3*σ)*Real.sqrt (euclidSq p):=
      Real.sqrt_mul (by positivity) _
    have H:=hT (londonModeDipolePull home d p) (londonModeDipolePull home d q)
    refine H.trans ?_
    have Hmul:=mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hLim,hLim] at Hmul
    calc
      _=C*(Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d p))*
        Real.sqrt (weightedSq (fun a:S×Fin 3=>w a.1) (londonModeDipolePull home d q))):=by ring
      _≤C*((Real.sqrt (3*σ)*Real.sqrt (euclidSq p))*(Real.sqrt (3*σ)*Real.sqrt (euclidSq q))):=mul_le_mul_of_nonneg_left Hmul hC
      _=_:=by
        rw [show (Real.sqrt (3*σ)*Real.sqrt (euclidSq p))*(Real.sqrt (3*σ)*Real.sqrt (euclidSq q))=
          (Real.sqrt (3*σ))^2*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q) by ring,Real.sq_sqrt (by positivity)]
        ring

#print axioms actual_london_dependent_dipole_kernel
end
end LondonLower
