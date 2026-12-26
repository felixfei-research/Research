import LondonActualPhysicalFiniteNonpair
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

def londonTensorSpectators (s t:S)(c d:(k:S)→J k):ℝ:=
  ∏k∈(Finset.univ.erase s).erase t,if c k=d k then 1 else 0

lemma london_tensor_spectators_exact (s t:S)(hst:s≠t)(c d:(k:S)→J k):
    londonTensorSpectators J s t c d=
      if d=Function.update (Function.update c s (d s)) t (d t) then 1 else 0:=by
  unfold londonTensorSpectators
  by_cases h:d=Function.update (Function.update c s (d s)) t (d t)
  · rw [if_pos h]
    apply Finset.prod_eq_one;intro k hk
    have hk₁:k≠s:=(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk₂:k≠t:=(Finset.mem_erase.mp hk).1
    have H:=congrFun h k
    rw [Function.update_of_ne hk₂,Function.update_of_ne hk₁] at H
    simp [H]
  · rw [if_neg h]
    have H:∃k∈(Finset.univ.erase s).erase t,c k≠d k:=by
      by_contra! H
      apply h
      funext k
      by_cases h₁:k=s
      · subst k
        rw [Function.update_of_ne hst,Function.update_self]
      · by_cases h₂:k=t
        · subst k;rw [Function.update_self]
        · rw [Function.update_of_ne h₂,Function.update_of_ne h₁]
          exact (H k (Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,Finset.mem_univ _⟩⟩)).symm
    obtain ⟨k,hk,hkd⟩:=H
    exact Finset.prod_eq_zero hk (if_neg hkd)

lemma london_tensor_spectator_sum (s t:S)(hst:s≠t)(c:(k:S)→J k)(A:J s→J t→((k:S)→J k)→ℝ):
    (∑d:((k:S)→J k),A (d s) (d t) d*londonTensorSpectators J s t c d)=
      ∑i:J s,∑j:J t,A i j (Function.update (Function.update c s i) t j):=by
  let f:=fun d:((k:S)→J k)=>(d s,d t)
  rw [←Finset.sum_fiberwise Finset.univ f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  let d:=Function.update (Function.update c s i) t j
  have hs:d s=i:=by unfold d;rw [Function.update_of_ne hst,Function.update_self]
  have ht:d t=j:=by unfold d;rw [Function.update_self]
  have hd:d∈Finset.univ.filter (fun d'=>f d'=(i,j)):=by simp [f,hs,ht]
  rw [Finset.sum_eq_single d]
  · rw [hs,ht,london_tensor_spectators_exact J s t hst c d,hs,ht,if_pos rfl,mul_one]
  · intro d' hd' hne
    have H: f d'=(i,j):=(Finset.mem_filter.mp hd').2
    have hds:d' s=i:=congrArg Prod.fst H
    have hdt:d' t=j:=congrArg Prod.snd H
    rw [london_tensor_spectators_exact J s t hst c d',hds,hdt,if_neg hne,mul_zero]
  · exact fun h=>False.elim (h hd)

/-- Both coordinate multiplications, acting on distinct finite
physical sites, have the exact matrix expectation with Kronecker
spectator factors. -/
theorem actual_london_tensor_two_site_expectation (s t:S)(hst:s≠t)(A:J s→J s→ℝ)(B:J t→J t→ℝ)
    (v:EuclideanSpace ℝ ((k:S)→J k)):
    ⟪v,londonFiniteTensorSiteOperator J s A (londonFiniteTensorSiteOperator J t B v)⟫_ℝ=
      ∑c:((k:S)→J k),∑d:((k:S)→J k),v c*v d*A (c s) (d s)*B (c t) (d t)*londonTensorSpectators J s t c d:=by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,london_finite_tensor_site_operator_apply,Function.update_of_ne (Ne.symm hst),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro c _
  have H:=london_tensor_spectator_sum J s t hst c (fun i j d=>v c*v d*A (c s) i*B (c t) j)
  rw [H]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

#print axioms actual_london_tensor_two_site_expectation
end
end LondonLower
