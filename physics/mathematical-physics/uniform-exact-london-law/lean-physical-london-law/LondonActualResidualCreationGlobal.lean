import LondonActualTensorResidualSectors
namespace LondonLower
noncomputable section
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

def londonResidualModeKernel (A:(s t:S)→(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (i j:Σs:S,I s):ℝ:=if i.1=j.1 then 0 else A i.1 j.1 (none,none) (some i.2,some j.2)

lemma london_tensor_residual_creation_local (A:(s t:S)→(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (s t:S)(hst:s≠t)(v:LondonTensorH I):
    let M:=londonFiniteTensorPairOperator (fun s=>Option (I s)) s t (A s t)
    let F:=fun c:LondonSiteOccupation (fun i:Σs:S,I s=>i.1)=>v ((londonTensorOccupationEquiv I).symm c)
    ⟪londonTensorSector I s t false false v,M (londonTensorSector I s t true true v)⟫_ℝ=
      ∑i:I s,∑j:I t,londonResidualModeKernel I A ⟨s,i⟩ ⟨t,j⟩*
        londonSitePairTransfer (fun i:Σs:S,I s=>i.1) F ⟨s,i⟩ ⟨t,j⟩:=by
  intro M F
  unfold M
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,london_finite_tensor_pair_apply,Fintype.sum_prod_type,Finset.sum_mul,
    london_sector_apply,londonSectorMask,Function.update_of_ne hst,Function.update_self,londonExcMask,londonVacMask]
  have E(c:(s:S)→Option (I s)):
      (∑i:Option (I s),∑j:Option (I t),
      A s t (c s,c t) (i,j)*((if i=none then 0 else 1)*((if j=none then 0 else 1)*v (Function.update (Function.update c s i) t j)))*
      ((if c s=none then 1 else 0)*((if c t=none then 1 else 0)*v c)))=
      ∑i:I s,∑j:I t,if c s=none∧c t=none then
        A s t (none,none) (some i,some j)*v (Function.update (Function.update c s (some i)) t (some j))*v c else 0:=by
    rw [Fintype.sum_option]
    simp only [if_true,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,Option.some_ne_none,if_false,mul_one]
    apply Finset.sum_congr rfl;intro i _
    rw [Fintype.sum_option]
    simp only [if_true,mul_zero,zero_mul,zero_add,Option.some_ne_none,if_false,mul_one]
    apply Finset.sum_congr rfl;intro j _
    by_cases hs:c s=none <;> by_cases ht:c t=none <;> simp [hs,ht] <;> ring
  -- reduce each mask on the updated pair; the outer coefficient is
  -- the vacuum-sector spectator amplitude.
  have H(c:(s:S)→Option (I s)):
      (∑i:Option (I s),∑j:Option (I t),
      A s t (c s,c t) (i,j)*
        ((if i=none then 0 else 1)*((if j=none then 0 else 1)*v (Function.update (Function.update c s i) t j)))*
        ((if c s=none then 1 else 0)*((if c t=none then 1 else 0)*v c)))=
      ∑i:I s,∑j:I t,if c s=none∧c t=none then
        A s t (none,none) (some i,some j)*v (Function.update (Function.update c s (some i)) t (some j))*v c else 0:=E c
  simp only [Bool.false_eq_true,if_false,if_true]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  unfold londonResidualModeKernel londonSitePairTransfer
  rw [if_neg hst,dif_pos hst,Finset.mul_sum]
  have hF(c:(s:S)→Option (I s)):F (londonTensorToOccupation I c)=v c:=
    congrArg v ((londonTensorOccupationEquiv I).symm_apply_apply c)
  apply Fintype.sum_equiv (londonTensorOccupationEquiv I)
  intro c
  change (if c s=none∧c t=none then
        A s t (none,none) (some i,some j)*v (Function.update (Function.update c s (some i)) t (some j))*v c else 0)=
    A s t (none,none) (some i,some j)*(if (londonTensorToOccupation I c).val s=none∧(londonTensorToOccupation I c).val t=none then
      F (londonSiteExcitePair (fun i:Σs:S,I s=>i.1) (londonTensorToOccupation I c) ⟨s,i⟩ ⟨t,j⟩ hst)*F (londonTensorToOccupation I c) else 0)
  simp only [london_tensor_occupation_eq_none]
  rw [←london_tensor_occupation_excite_pair I c s t hst i j,hF,hF]
  split <;> ring

/-- Global residual vacuum-to-double-excitation transfer is exactly
the residual Fock pair term. The true noncreation remainder, with
summable absolute two-site bounds, is a small multiple of actual
free excitation energy. No factor of particle count appears. -/
theorem actual_london_global_residual_noncreation
    (A:(s t:S)→(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (hZero:∀s i j,A s s i j=0)
    (hSym:∀s t i j,A s t i j=A s t j i)
    (hVacS:∀s t i j,A s t (none,i) (none,j)=0)(hVacT:∀s t i j,A s t (i,none) (j,none)=0)
    (C:S→S→ℝ)(hC:∀s t,0≤C s t)(hCSym:∀s t,C s t=C t s)(hC0:∀s,C s s=0)
    (hNorm:∀s t (f:Option (I s)×Option (I t)→ℝ),
      (∑i:Option (I s)×Option (I t),(∑j:Option (I s)×Option (I t),A s t i j*f j)^2)≤C s t^2*∑i:Option (I s)×Option (I t),(f i)^2)
    {r g:ℝ}(hr:0≤r)(hg:0<g)(hRow:∀s,∑t,C s t≤r)
    (a:(s:S)→I s→ℝ)(hGap:∀s i,g≤a s i)(v:LondonTensorH I):
    let F:=fun c:LondonSiteOccupation (fun i:Σs:S,I s=>i.1)=>v ((londonTensorOccupationEquiv I).symm c)
    let M:=fun s t=>londonFiniteTensorPairOperator (fun s=>Option (I s)) s t (A s t)
    let K:=londonResidualModeKernel I A
    |(1/2:ℝ)*(∑s:S,∑t:S,⟪v,M s t v⟫_ℝ)-londonSitePairEnergy (fun i:Σs:S,I s=>i.1) F K|≤
      (7*r/g)*londonTensorFreeEnergy I a v:=by
  intro F M K
  let q:=fun s=>‖londonTensorExcited I s v‖^2
  let p:=fun s t=>⟪londonTensorSector I s t false false v,M s t (londonTensorSector I s t true true v)⟫_ℝ
  let R:=fun s t=>⟪v,M s t v⟫_ℝ-2*p s t
  have hPoint(s t:S):|R s t|≤7*C s t*(q s+q t):=by
    by_cases h:s=t
    · subst t
      have H(w:LondonTensorH I):M s s w=0:=by
        apply PiLp.ext;intro c
        simp [M,london_finite_tensor_pair_apply,hZero]
      simp [R,p,H,hC0]
    · exact actual_london_tensor_residual_noncreation I s t h (A s t) (hSym s t) (hVacS s t) (hVacT s t)
        (hC s t) (hNorm s t) v
  have hP(s t:S):p s t=∑i:I s,∑j:I t,K ⟨s,i⟩ ⟨t,j⟩*
    londonSitePairTransfer (fun i:Σs:S,I s=>i.1) F ⟨s,i⟩ ⟨t,j⟩:=by
    by_cases h:s=t
    · subst t
      have H(w:LondonTensorH I):M s s w=0:=by
        apply PiLp.ext;intro c
        simp [M,london_finite_tensor_pair_apply,hZero]
      simp [p,H,K,londonResidualModeKernel]
    · exact london_tensor_residual_creation_local I A s t h v
  have hPair:(∑s:S,∑t:S,p s t)=londonSitePairEnergy (fun i:Σs:S,I s=>i.1) F K:=by
    simp_rw [hP]
    unfold londonSitePairEnergy
    simp_rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl;intro s _
    rw [Finset.sum_comm]
  have hEq:(1/2:ℝ)*(∑s:S,∑t:S,⟪v,M s t v⟫_ℝ)-londonSitePairEnergy (fun i:Σs:S,I s=>i.1) F K=
    (1/2:ℝ)*(∑s:S,∑t:S,R s t):=by
    rw [←hPair]
    unfold R
    simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    ring
  rw [hEq,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
  have H:|∑s:S,∑t:S,R s t|≤∑s:S,∑t:S,|R s t|:=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _=>Finset.abs_sum_le_sum_abs _ _))
  have H1: (∑s:S,∑t:S,|R s t|)≤∑s:S,∑t:S,7*C s t*(q s+q t):=
    Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun t _=>hPoint s t))
  have H2:(∑s:S,∑t:S,7*C s t*(q s+q t))≤14*r*∑s:S,q s:=by
    have E:(∑s:S,∑t:S,7*C s t*(q s+q t))=14*∑s:S,q s*(∑t:S,C s t):=by
      have E0(s t:S):7*C s t*(q s+q t)=7*(q s*C s t)+7*(q t*C s t):=by ring
      simp_rw [E0,Finset.sum_add_distrib,←Finset.mul_sum]
      have E1:(∑s:S,∑t:S,q t*C s t)=∑s:S,∑t:S,q s*C s t:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro s _
        apply Finset.sum_congr rfl;intro t _
        rw [hCSym]
      rw [E1]
      simp_rw [←Finset.mul_sum]
      ring
    rw [E]
    calc
      _≤14*(∑s:S,q s*r):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hRow s) (sq_nonneg _))) (by norm_num)
      _=_:=by rw [←Finset.sum_mul];ring
  have hG:=london_tensor_excited_gap I a hg hGap v
  change g*(∑s:S,q s)≤_ at hG
  have H3:(∑s:S,q s)≤londonTensorFreeEnergy I a v/g:=(le_div_iff₀ hg).2 (by linarith only [hG])
  calc
    _≤(1/2:ℝ)*(14*r*∑s:S,q s):=mul_le_mul_of_nonneg_left (H.trans (H1.trans H2)) (by norm_num)
    _≤(1/2:ℝ)*(14*r*(londonTensorFreeEnergy I a v/g)):=by gcongr
    _=_:=by ring

#print axioms actual_london_global_residual_noncreation
end
end LondonLower
