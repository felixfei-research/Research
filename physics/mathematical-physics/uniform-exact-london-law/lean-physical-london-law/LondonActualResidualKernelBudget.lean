import LondonActualResidualCreationGlobal
namespace LondonLower
noncomputable section
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

lemma london_residual_kernel_block (A:(s t:S)→(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (C:S→S→ℝ)(hC:∀s t,0≤C s t)
    (hNorm:∀s t (f:Option (I s)×Option (I t)→ℝ),
      (∑i:Option (I s)×Option (I t),(∑j:Option (I s)×Option (I t),A s t i j*f j)^2)≤C s t^2*∑i:Option (I s)×Option (I t),(f i)^2)
    (s t:S)(p:I s→ℝ)(q:I t→ℝ):
    |∑i:I s,∑j:I t,p i*londonResidualModeKernel I A ⟨s,i⟩ ⟨t,j⟩*q j|≤
      C s t*Real.sqrt (∑i:I s,(p i)^2)*Real.sqrt (∑j:I t,(q j)^2):=by
  by_cases h:s=t
  · subst t
    simp [londonResidualModeKernel]
    exact mul_nonneg (mul_nonneg (hC s s) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

  · let f:=fun ij:Option (I s)×Option (I t)=>ij.1.elim 0 (fun i=>ij.2.elim 0 (fun j=>p i*q j))
    have hF:(∑ij:Option (I s)×Option (I t),(f ij)^2)=
      (∑i:I s,(p i)^2)*(∑j:I t,(q j)^2):=by
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      simp only [f,Option.elim_none,zero_pow (by norm_num:2≠0),Finset.sum_const_zero,zero_add]
      simp_rw [Fintype.sum_option,Option.elim_some,Option.elim_none,zero_pow (by norm_num:2≠0),zero_add,mul_pow]
      exact (Finset.sum_mul_sum _ _ _ _).symm
    have hRow:(∑ij:Option (I s)×Option (I t),A s t (none,none) ij*f ij)=
        ∑i:I s,∑j:I t,p i*londonResidualModeKernel I A ⟨s,i⟩ ⟨t,j⟩*q j:=by
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      simp only [f,Option.elim_none,mul_zero,Finset.sum_const_zero,zero_add]
      simp_rw [Fintype.sum_option,Option.elim_some,Option.elim_none,mul_zero,zero_add]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      simp [londonResidualModeKernel,h]
      ring
    have hVac: (∑j:Option (I s)×Option (I t),A s t (none,none) j*f j)^2≤
        ∑i:Option (I s)×Option (I t),(∑j:Option (I s)×Option (I t),A s t i j*f j)^2:=
      Finset.single_le_sum (f:=fun i:Option (I s)×Option (I t)=>(∑j:Option (I s)×Option (I t),A s t i j*f j)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ (none,none))
    have H:=hVac.trans (hNorm s t f)
    rw [hRow,hF] at H
    have hp:0≤∑i:I s,(p i)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    have hq:0≤∑j:I t,(q j)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
    have H2:(C s t*Real.sqrt (∑i:I s,(p i)^2)*Real.sqrt (∑j:I t,(q j)^2))^2=
      C s t^2*((∑i:I s,(p i)^2)*(∑j:I t,(q j)^2)):=by
      rw [mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq];ring
    nlinarith only [H,H2,sq_abs (∑i:I s,∑j:I t,p i*londonResidualModeKernel I A ⟨s,i⟩ ⟨t,j⟩*q j),
      abs_nonneg (∑i:I s,∑j:I t,p i*londonResidualModeKernel I A ⟨s,i⟩ ⟨t,j⟩*q j),
      mul_nonneg (mul_nonneg (hC s t) (Real.sqrt_nonneg (∑i:I s,(p i)^2))) (Real.sqrt_nonneg (∑j:I t,(q j)^2))]

/-- Global actual Taylor transition kernel has an operator norm
bounded by the true summable pair row, not by the number of
Galerkin modes or the number of physical nuclei. -/
theorem actual_london_residual_kernel_norm (A:(s t:S)→(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (C:S→S→ℝ)(hC:∀s t,0≤C s t)(hCSym:∀s t,C s t=C t s)
    (hNorm:∀s t (f:Option (I s)×Option (I t)→ℝ),
      (∑i:Option (I s)×Option (I t),(∑j:Option (I s)×Option (I t),A s t i j*f j)^2)≤C s t^2*∑i:Option (I s)×Option (I t),(f i)^2)
    {r:ℝ}(hr:0≤r)(hRow:∀s,∑t,C s t≤r)
    (hSym:∀s t i j,A s t (none,none) (some i,some j)=A t s (none,none) (some j,some i)):
    let K:=londonResidualModeKernel I A
    (∀i j,K i j=K j i)∧(∀i j,i.1=j.1→K i j=0)∧
      ∀p q,|tensorPair K p q|≤r*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q):=by
  intro K
  have hKSym(i j:Σs:S,I s):K i j=K j i:=by
    unfold K londonResidualModeKernel
    by_cases h:i.1=j.1
    · simp [h]
    · simp [h,Ne.symm h,hSym]
  have hK0(i j:Σs:S,I s)(h:i.1=j.1):K i j=0:=by simp [K,londonResidualModeKernel,h]
  refine ⟨hKSym,hK0,?_⟩
  let w:=fun _:(Σs:S,I s)=> (1:ℝ)
  have hE(p:(Σs:S,I s)→ℝ):weightedSq w p=euclidSq p:=by simp [weightedSq,euclidSq,w]
  have hQuad(p:(Σs:S,I s)→ℝ):|tensorPair K p p|≤r*weightedSq w p:=by
    let N:=fun s=>Real.sqrt (∑i:I s,(p ⟨s,i⟩)^2)
    have hN(s:S):0≤N s:=Real.sqrt_nonneg _
    have hN2(s:S):N s^2=∑i:I s,(p ⟨s,i⟩)^2:=Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    have hEq:tensorPair K p p=∑s:S,∑t:S,∑i:I s,∑j:I t,p ⟨s,i⟩*K ⟨s,i⟩ ⟨t,j⟩*p ⟨t,j⟩:=by
      unfold tensorPair
      simp_rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl;intro s _
      rw [Finset.sum_comm]
    rw [hEq,hE]
    have h1:|∑s:S,∑t:S,∑i:I s,∑j:I t,p ⟨s,i⟩*K ⟨s,i⟩ ⟨t,j⟩*p ⟨t,j⟩|≤
      ∑s:S,∑t:S,|∑i:I s,∑j:I t,p ⟨s,i⟩*K ⟨s,i⟩ ⟨t,j⟩*p ⟨t,j⟩|:=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _=>Finset.abs_sum_le_sum_abs _ _))
    have h2:(∑s:S,∑t:S,|∑i:I s,∑j:I t,p ⟨s,i⟩*K ⟨s,i⟩ ⟨t,j⟩*p ⟨t,j⟩|)≤
      ∑s:S,∑t:S,C s t*N s*N t:=
      Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun t _=>london_residual_kernel_block I A C hC hNorm s t (fun i=>p ⟨s,i⟩) (fun j=>p ⟨t,j⟩)))
    have h3:(∑s:S,∑t:S,C s t*N s*N t)≤∑s:S,∑t:S,C s t*((N s)^2+(N t)^2)/2:=by
      apply Finset.sum_le_sum;intro s _
      apply Finset.sum_le_sum;intro t _
      have H:N s*N t≤((N s)^2+(N t)^2)/2:=by nlinarith [sq_nonneg (N s-N t)]
      exact (show C s t*N s*N t=C s t*(N s*N t) by ring).le.trans
        ((mul_le_mul_of_nonneg_left H (hC s t)).trans_eq (by ring))
    have h4:(∑s:S,∑t:S,C s t*((N s)^2+(N t)^2)/2)=∑s:S,N s^2*(∑t:S,C s t):=by
      have H(s t:S):C s t*(N s^2+N t^2)/2=(1/2:ℝ)*(N s^2*C s t)+(1/2:ℝ)*(N t^2*C s t):=by ring
      simp_rw [H,Finset.sum_add_distrib,←Finset.mul_sum]
      have H':(∑s:S,∑t:S,N t^2*C s t)=∑s:S,∑t:S,N s^2*C s t:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro s _
        apply Finset.sum_congr rfl;intro t _
        rw [hCSym]
      rw [H']
      simp_rw [←Finset.mul_sum]
      ring
    have h5:(∑s:S,N s^2*(∑t:S,C s t))≤r*euclidSq p:=by
      calc
        _≤∑s:S,N s^2*r:=Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hRow s) (sq_nonneg _))
        _=_:=by
          simp_rw [hN2,←Finset.sum_mul]
          unfold euclidSq
          rw [Fintype.sum_sigma]
          ring
    exact h1.trans (h2.trans (h3.trans (h4.le.trans h5)))
  intro p q
  have H:=actual_weighted_tensor_bilinear w K (fun _=>zero_lt_one) hr hKSym hQuad p q
  rwa [hE,hE] at H

/-- Residual transition square trace is controlled by the actual
two-site potential bounds, with no Galerkin dimension factor. -/
theorem actual_london_residual_kernel_square_trace (A:(s t:S)→(Option (I s)×Option (I t))→(Option (I s)×Option (I t))→ℝ)
    (C:S→S→ℝ)(hC:∀s t,0≤C s t)
    (hSym:∀s t i j,A s t i j=A s t j i)
    (hNorm:∀s t (f:Option (I s)×Option (I t)→ℝ),
      (∑i:Option (I s)×Option (I t),(∑j:Option (I s)×Option (I t),A s t i j*f j)^2)≤C s t^2*∑i:Option (I s)×Option (I t),(f i)^2):
    (∑i:Σs:S,I s,∑j:Σs:S,I s,(londonResidualModeKernel I A i j)^2)≤∑s:S,∑t:S,(C s t)^2:=by
  have hPair(s t:S):(∑i:I s,∑j:I t,(londonResidualModeKernel I A ⟨s,i⟩ ⟨t,j⟩)^2)≤C s t^2:=by
    by_cases h:s=t
    · subst t
      simp [londonResidualModeKernel]
      positivity
    · let f:=fun ij:Option (I s)×Option (I t)=>if ij=(none,none) then (1:ℝ) else 0
      have hF:(∑ij:Option (I s)×Option (I t),(f ij)^2)=1:=by
        unfold f
        rw [Finset.sum_eq_single (none,none)]
        · simp
        · intro i _ hi;simp [hi]
        · simp
      have hRow(i:Option (I s)×Option (I t)):(∑j:Option (I s)×Option (I t),A s t i j*f j)=A s t (none,none) i:=by
        rw [Finset.sum_eq_single (none,none)]
        · simp [f,hSym]
        · intro j _ hj;simp [f,hj]
        · simp
      have H:=hNorm s t f
      simp_rw [hRow,hF,mul_one] at H
      rw [Fintype.sum_prod_type,Fintype.sum_option] at H
      have H1: (∑i:Option (I t),A s t (none,none) (none,i)^2)≥0:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
      have H2(i:I s):(∑j:I t,A s t (none,none) (some i,some j)^2)≤∑j:Option (I t),A s t (none,none) (some i,j)^2:=by
        rw [Fintype.sum_option]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have H3:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈Finset.univ)=>H2 i)
      simp only [londonResidualModeKernel,if_neg h]
      linarith only [H,H1,H3]
  simp_rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum;intro s _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun t _=>hPair s t)

#print axioms actual_london_residual_kernel_norm
#print axioms actual_london_residual_kernel_square_trace
end
end LondonLower
