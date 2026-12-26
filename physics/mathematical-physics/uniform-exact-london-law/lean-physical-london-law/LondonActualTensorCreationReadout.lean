import LondonActualDependentDipoleKernel
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

def londonTensorCreationLowerMatrix (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)
    (a:S×Fin 3)(i j:Option (I a.1)):ℝ:=londonVacMask i*D a i j*londonExcMask j

def londonTensorCreationRaiseMatrix (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)
    (a:S×Fin 3)(i j:Option (I a.1)):ℝ:=londonExcMask i*D a i j*londonVacMask j

lemma london_tensor_lower_matrix (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)(a:S×Fin 3)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    londonLowerBlock (londonTensorVacuum I a.1) (londonTensorExcited I a.1)
      (londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (D a)) v=
      londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationLowerMatrix I D a) v:=
  london_tensor_masked_site_operator (fun s=>Option (I s)) a.1 londonVacMask londonExcMask (D a) v

lemma london_tensor_raise_matrix (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)(a:S×Fin 3)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    londonRaiseBlock (londonTensorVacuum I a.1) (londonTensorExcited I a.1)
      (londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (D a)) v=
      londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationRaiseMatrix I D a) v:=
  london_tensor_masked_site_operator (fun s=>Option (I s)) a.1 londonExcMask londonVacMask (D a) v

lemma london_tensor_creation_reverse
    (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)(hD:∀a i j,D a i j=D a j i)
    (a b:S×Fin 3)(hab:a.1≠b.1)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let B:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationLowerMatrix I D a)
    let Bd:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationRaiseMatrix I D a)
    ⟪v,Bd a (Bd b v)⟫_ℝ=⟪v,B a (B b v)⟫_ℝ:=by
  intro B Bd
  have H(a:S×Fin 3):(fun i j=>londonTensorCreationRaiseMatrix I D a j i)=londonTensorCreationLowerMatrix I D a:=by
    funext i j
    unfold londonTensorCreationRaiseMatrix londonTensorCreationLowerMatrix
    rw [hD a j i]
    ring
  have hAdj(a:S×Fin 3)(u w:EuclideanSpace ℝ ((s:S)→Option (I s))):
      ⟪u,Bd a w⟫_ℝ=⟪B a u,w⟫_ℝ:=by
    unfold B Bd
    rw [actual_london_finite_tensor_site_adjoint,H]
  rw [hAdj,hAdj,real_inner_comm v (B b (B a v))]
  have Hc:=actual_london_finite_tensor_site_commute (fun s=>Option (I s)) a.1 b.1 hab
    (londonTensorCreationLowerMatrix I D a) (londonTensorCreationLowerMatrix I D b) v
  change B a (B b v)=B b (B a v) at Hc
  rw [←Hc]

/-- The dipole creation blocks pick precisely the two physical vacuum
sites, excite them into genuine one-body modes, and leave spectators
unchanged. -/
theorem actual_london_tensor_creation_lower_readout
    (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)(hD:∀a i j,D a i j=D a j i)
    (a b:S×Fin 3)(hab:a.1≠b.1)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let B:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationLowerMatrix I D a)
    ⟪v,B a (B b v)⟫_ℝ=
      ∑c:((s:S)→Option (I s)),∑i:I a.1,∑j:I b.1,
        if c a.1=none ∧ c b.1=none then
          D a (some i) none*D b (some j) none*v (Function.update (Function.update c a.1 (some i)) b.1 (some j))*v c else 0:=by
  intro B
  unfold B
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,london_finite_tensor_site_operator_apply,Function.update_of_ne (Ne.symm hab),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro c _
  rw [Fintype.sum_option]
  simp only [londonTensorCreationLowerMatrix,londonExcMask,if_pos rfl,if_true,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl;intro i _
  rw [Fintype.sum_option]
  simp only [londonExcMask,if_pos rfl,if_true,Option.some_ne_none,if_false,mul_zero,zero_mul,zero_add,mul_one]
  apply Finset.sum_congr rfl;intro j _
  by_cases h₁:c a.1=none <;> by_cases h₂:c b.1=none
  · simp [londonVacMask,h₁,h₂,hD a none (some i),hD b none (some j)]
    ring_nf; simp
  · simp [londonVacMask,h₁,h₂]
  · simp [londonVacMask,h₁,h₂]
  · simp [londonVacMask,h₁,h₂]

/-- The geometric two-creation part on actual tensor coefficients is
exactly the hard-core Fock pair form, including the factor one half
for the ordered site pair sum. -/
theorem actual_london_tensor_creation_fock
    (D:(a:S×Fin 3)→Option (I a.1)→Option (I a.1)→ℝ)(hD:∀a i j,D a i j=D a j i)
    (T:S×Fin 3→S×Fin 3→ℝ)(hZero:∀a b:S×Fin 3,a.1=b.1→T a b=0)
    (v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let home:=fun i:Σs:S,I s=>i.1
    let d:=fun (i:Σs:S,I s) k=>D (i.1,k) (some i.2) none
    let K:=londonModeDipoleKernel home T d
    let F:=fun c:LondonSiteOccupation home=>v ((londonTensorOccupationEquiv I).symm c)
    let X:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (D a)
    let lower:=fun a:S×Fin 3=>londonLowerBlock (londonTensorVacuum I a.1) (londonTensorExcited I a.1) (X a)
    let raise:=fun a:S×Fin 3=>londonRaiseBlock (londonTensorVacuum I a.1) (londonTensorExcited I a.1) (X a)
    (1/2:ℝ)*(∑a,∑b,T a b*⟪v,lower a (lower b v)+raise a (raise b v)⟫_ℝ)=londonSitePairEnergy home F K:=by
  intro home d K F X lower raise
  let B:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationLowerMatrix I D a)
  let Bd:=fun a:S×Fin 3=>londonFiniteTensorSiteOperator (fun s=>Option (I s)) a.1 (londonTensorCreationRaiseMatrix I D a)
  have hB(a:S×Fin 3)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):lower a v=B a v:=london_tensor_lower_matrix I D a v
  have hBd(a:S×Fin 3)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):raise a v=Bd a v:=london_tensor_raise_matrix I D a v
  have H(a b:S×Fin 3):T a b*⟪v,lower a (lower b v)+raise a (raise b v)⟫_ℝ=
      2*(T a b*⟪v,B a (B b v)⟫_ℝ):=by
    by_cases hab:a.1=b.1
    · simp [hZero a b hab]
    · rw [hB,hB,hBd,hBd,inner_add_right,london_tensor_creation_reverse I D hD a b hab]
      ring
  simp_rw [H,←Finset.mul_sum]
  rw [show (1/2:ℝ)*(2*∑a,∑b,T a b*⟪v,B a (B b v)⟫_ℝ)=∑a,∑b,T a b*⟪v,B a (B b v)⟫_ℝ by ring]
  have hF(c:(s:S)→Option (I s)):F (londonTensorToOccupation I c)=v c:=
    congrArg v ((londonTensorOccupationEquiv I).symm_apply_apply c)
  have Hpair(a b:S×Fin 3): T a b*⟪v,B a (B b v)⟫_ℝ=
      ∑i:I a.1,∑j:I b.1,d ⟨a.1,i⟩ a.2*T a b*d ⟨b.1,j⟩ b.2*
        londonSitePairTransfer home F ⟨a.1,i⟩ ⟨b.1,j⟩:=by
    by_cases hab:a.1=b.1
    · simp [hZero a b hab]
    · rw [actual_london_tensor_creation_lower_readout I D hD a b hab]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _
      unfold londonSitePairTransfer
      change _=d ⟨a.1,i⟩ a.2*T a b*d ⟨b.1,j⟩ b.2*
        (if h:a.1≠b.1 then ∑c:LondonSiteOccupation home,if c.val a.1=none ∧ c.val b.1=none then
            F (londonSiteExcitePair home c ⟨a.1,i⟩ ⟨b.1,j⟩ h)*F c else 0 else 0)
      rw [dif_pos hab,Finset.mul_sum]
      apply Fintype.sum_equiv (londonTensorOccupationEquiv I)
      intro c
      change T a b*(if c a.1=none ∧ c b.1=none then
          D a (some i) none*D b (some j) none*v (Function.update (Function.update c a.1 (some i)) b.1 (some j))*v c else 0)=
        d ⟨a.1,i⟩ a.2*T a b*d ⟨b.1,j⟩ b.2*
          (if (londonTensorToOccupation I c).val a.1=none ∧ (londonTensorToOccupation I c).val b.1=none then
          F (londonSiteExcitePair home (londonTensorToOccupation I c) ⟨a.1,i⟩ ⟨b.1,j⟩ hab)*F (londonTensorToOccupation I c) else 0)
      simp only [london_tensor_occupation_eq_none]
      rw [←london_tensor_occupation_excite_pair I c a.1 b.1 hab i j,hF,hF]
      split <;> simp [d] <;> ring
  simp_rw [Hpair]
  unfold londonSitePairEnergy K londonModeDipoleKernel
  simp_rw [Fintype.sum_prod_type,Fintype.sum_sigma,Finset.sum_mul]
  -- regroup the four local labels and the two physical sites
  have E(s:S)(k:Fin 3):
      (∑t:S,∑l:Fin 3,∑i:I s,∑j:I t,d ⟨s,i⟩ k*T (s,k) (t,l)*d ⟨t,j⟩ l*londonSitePairTransfer home F ⟨s,i⟩ ⟨t,j⟩)=
      ∑i:I s,∑t:S,∑j:I t,∑l:Fin 3,d ⟨s,i⟩ k*T (s,k) (t,l)*d ⟨t,j⟩ l*londonSitePairTransfer home F ⟨s,i⟩ ⟨t,j⟩:=by
    calc
      _=∑t:S,∑i:I s,∑l:Fin 3,∑j:I t,d ⟨s,i⟩ k*T (s,k) (t,l)*d ⟨t,j⟩ l*londonSitePairTransfer home F ⟨s,i⟩ ⟨t,j⟩:=by
        apply Finset.sum_congr rfl;intro t _
        rw [Finset.sum_comm]
      _=∑i:I s,∑t:S,∑l:Fin 3,∑j:I t,d ⟨s,i⟩ k*T (s,k) (t,l)*d ⟨t,j⟩ l*londonSitePairTransfer home F ⟨s,i⟩ ⟨t,j⟩:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl;intro i _
        apply Finset.sum_congr rfl;intro t _
        rw [Finset.sum_comm]
  simp_rw [E]
  apply Finset.sum_congr rfl;intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro t _
  rw [Finset.sum_comm]

#print axioms actual_london_tensor_creation_fock
end
end LondonLower
