import LondonActualNeutralTaylorResidual
namespace LondonLower
noncomputable section
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

def londonTensorPairRest (s t:S)(h:s≠t):Type _:=
  (r:{r:{k:S // k≠s} // r≠⟨t,Ne.symm h⟩})→J r.val.val

noncomputable instance (s t:S)(h:s≠t):Fintype (londonTensorPairRest J s t h):=by
  unfold londonTensorPairRest
  infer_instance

def londonTensorPairSplit (s t:S)(h:s≠t):((k:S)→J k)≃J s×(J t×londonTensorPairRest J s t h):=
  (Equiv.piSplitAt s J).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt ⟨t,Ne.symm h⟩ (fun k:{k:S // k≠s}=>J k.val)))

lemma london_tensor_pair_split_update (s t:S)(h:s≠t)(c:(k:S)→J k)(i:J s)(j:J t):
    londonTensorPairSplit J s t h (Function.update (Function.update c s i) t j)=
      (i,j,(londonTensorPairSplit J s t h c).2.2):=by
  apply Prod.ext
  · change (Function.update (Function.update c s i) t j) s=i
    rw [Function.update_of_ne h,Function.update_self]
  · apply Prod.ext
    · change (Function.update (Function.update c s i) t j) t=j
      rw [Function.update_self]
    · funext r
      change (Function.update (Function.update c s i) t j) r.val.val=c r.val.val
      have H:r.val.val≠t:=fun H=>r.property (Subtype.ext H)
      rw [Function.update_of_ne H,Function.update_of_ne r.val.property]

lemma london_tensor_pair_combine_update (s t:S)(h:s≠t)(i i':J s)(j j':J t)(r:londonTensorPairRest J s t h):
    Function.update (Function.update ((londonTensorPairSplit J s t h).symm (i,j,r)) s i') t j'=
      (londonTensorPairSplit J s t h).symm (i',j',r):=by
  apply (londonTensorPairSplit J s t h).injective
  rw [london_tensor_pair_split_update,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma london_tensor_pair_combine_left (s t:S)(h:s≠t)(i:J s)(j:J t)(r:londonTensorPairRest J s t h):
    (londonTensorPairSplit J s t h).symm (i,j,r) s=i:=
  congrArg Prod.fst ((londonTensorPairSplit J s t h).apply_symm_apply (i,j,r))

lemma london_tensor_pair_combine_right (s t:S)(h:s≠t)(i:J s)(j:J t)(r:londonTensorPairRest J s t h):
    (londonTensorPairSplit J s t h).symm (i,j,r) t=j:=
  congrArg (fun p:J s×(J t×londonTensorPairRest J s t h)=>p.2.1) ((londonTensorPairSplit J s t h).apply_symm_apply (i,j,r))

lemma london_tensor_pair_sum (s t:S)(h:s≠t)(f:((k:S)→J k)→ℝ):
    (∑c:((k:S)→J k),f c)=
      ∑r:londonTensorPairRest J s t h,∑p:J s×J t,f ((londonTensorPairSplit J s t h).symm (p.1,p.2,r)):=by
  calc
    _=∑p:J s×(J t×londonTensorPairRest J s t h),f ((londonTensorPairSplit J s t h).symm p):=
      Fintype.sum_equiv (londonTensorPairSplit J s t h) _ _ (fun c=>congrArg f ((londonTensorPairSplit J s t h).symm_apply_apply c).symm)
    _=_:=by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have H(j:J t):(∑i:J s,∑r:londonTensorPairRest J s t h,f ((londonTensorPairSplit J s t h).symm (i,j,r)))=
        ∑r:londonTensorPairRest J s t h,∑i:J s,f ((londonTensorPairSplit J s t h).symm (i,j,r)):=Finset.sum_comm
      simp_rw [H]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro r _
      rw [Finset.sum_comm]

def londonFiniteTensorPairOperator (s t:S)(A:(J s×J t)→(J s×J t)→ℝ):
    EuclideanSpace ℝ ((s:S)→J s)→ₗ[ℝ]EuclideanSpace ℝ ((s:S)→J s) where
  toFun v:=WithLp.toLp 2 (fun c=>∑p:J s×J t,A (c s,c t) p*v (Function.update (Function.update c s p.1) t p.2))
  map_add':=by
    intro u v
    apply PiLp.ext;intro c
    change (∑p:J s×J t,A (c s,c t) p*(u (Function.update (Function.update c s p.1) t p.2)+v (Function.update (Function.update c s p.1) t p.2)))=_
    change _=(∑p:J s×J t,A (c s,c t) p*u (Function.update (Function.update c s p.1) t p.2))+
        (∑p:J s×J t,A (c s,c t) p*v (Function.update (Function.update c s p.1) t p.2))
    simp_rw [mul_add,Finset.sum_add_distrib]
  map_smul':=by
    intro z v
    apply PiLp.ext;intro c
    change (∑p:J s×J t,A (c s,c t) p*(z*v (Function.update (Function.update c s p.1) t p.2)))=
      z*∑p:J s×J t,A (c s,c t) p*v (Function.update (Function.update c s p.1) t p.2)
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;ring

lemma london_finite_tensor_pair_apply (s t:S)(A:(J s×J t)→(J s×J t)→ℝ)
    (v:EuclideanSpace ℝ ((s:S)→J s))(c:(s:S)→J s):
    londonFiniteTensorPairOperator J s t A v c=
      ∑p:J s×J t,A (c s,c t) p*v (Function.update (Function.update c s p.1) t p.2):=rfl

/-- A bounded genuine two-site compression has the identical
operator norm bound in the full heterogeneous tensor Hilbert space,
uniformly in all spectator dimensions and counts. -/
theorem actual_london_finite_tensor_pair_norm (s t:S)(h:s≠t)(A:(J s×J t)→(J s×J t)→ℝ){C:ℝ}(hC:0≤C)
    (hA:∀f:J s×J t→ℝ,(∑i:J s×J t,(∑j:J s×J t,A i j*f j)^2)≤C^2*∑i:J s×J t,(f i)^2)
    (v:EuclideanSpace ℝ ((s:S)→J s)):
    ‖londonFiniteTensorPairOperator J s t A v‖≤C*‖v‖:=by
  have H:‖londonFiniteTensorPairOperator J s t A v‖^2≤(C*‖v‖)^2:=by
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs,london_finite_tensor_pair_apply]
    rw [london_tensor_pair_sum J s t h,london_tensor_pair_sum J s t h,Finset.mul_sum]
    apply Finset.sum_le_sum;intro r _
    simp only [london_tensor_pair_combine_left,london_tensor_pair_combine_right,Prod.mk.eta]
    convert hA (fun p=>v ((londonTensorPairSplit J s t h).symm (p.1,p.2,r))) using 1
    apply Finset.sum_congr rfl;intro p _
    congr 1
    apply Finset.sum_congr rfl;intro q _
    rw [london_tensor_pair_combine_update J s t h p.1 q.1 p.2 q.2 r]
  nlinarith only [H,norm_nonneg (londonFiniteTensorPairOperator J s t A v),mul_nonneg hC (norm_nonneg v)]

lemma london_tensor_pair_adjoint (s t:S)(h:s≠t)(A:(J s×J t)→(J s×J t)→ℝ)
    (u v:EuclideanSpace ℝ ((s:S)→J s)):
    ⟪u,londonFiniteTensorPairOperator J s t A v⟫_ℝ=
      ⟪londonFiniteTensorPairOperator J s t (fun i j=>A j i) u,v⟫_ℝ:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real,london_finite_tensor_pair_apply]
  rw [london_tensor_pair_sum J s t h,london_tensor_pair_sum J s t h]
  apply Finset.sum_congr rfl;intro r _
  simp only [london_tensor_pair_combine_left,london_tensor_pair_combine_right,Prod.mk.eta,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro p _
  apply Finset.sum_congr rfl;intro q _
  rw [london_tensor_pair_combine_update J s t h q.1 p.1 q.2 p.2 r,london_tensor_pair_combine_update J s t h p.1 q.1 p.2 q.2 r]
  ring

#print axioms actual_london_finite_tensor_pair_norm
end
end LondonLower
