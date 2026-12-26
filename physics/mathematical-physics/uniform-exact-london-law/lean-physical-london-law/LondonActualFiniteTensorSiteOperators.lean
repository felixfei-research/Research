import LondonActualLocalCoordinateDipole
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (J:S→Type*) [∀s,Fintype (J s)] [∀s,DecidableEq (J s)]

def londonFiniteTensorSiteAction (s:S)(A:J s→J s→ℝ)
    (v:EuclideanSpace ℝ ((s:S)→J s)):EuclideanSpace ℝ ((s:S)→J s):=
  WithLp.toLp 2 (fun c=>∑i:J s,A (c s) i*v (Function.update c s i))

def londonFiniteTensorSiteOperator (s:S)(A:J s→J s→ℝ):
    EuclideanSpace ℝ ((s:S)→J s)→ₗ[ℝ] EuclideanSpace ℝ ((s:S)→J s) where
  toFun:=londonFiniteTensorSiteAction J s A
  map_add':=by
    intro u v
    apply PiLp.ext
    intro c
    change ∑i:J s,A (c s) i*(u (Function.update c s i)+v (Function.update c s i))=_
    change _=(∑i:J s,A (c s) i*u (Function.update c s i))+(∑i:J s,A (c s) i*v (Function.update c s i))
    simp_rw [mul_add,Finset.sum_add_distrib]
  map_smul':=by
    intro z v
    apply PiLp.ext
    intro c
    change ∑i:J s,A (c s) i*(z*v (Function.update c s i))=z*∑i:J s,A (c s) i*v (Function.update c s i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring

lemma london_finite_tensor_site_operator_apply (s:S)(A:J s→J s→ℝ)(v:EuclideanSpace ℝ ((s:S)→J s))(c:(s:S)→J s):
    londonFiniteTensorSiteOperator J s A v c=∑i:J s,A (c s) i*v (Function.update c s i):=rfl

lemma london_tensor_split_update (s:S)(c:(s:S)→J s)(i:J s):
    Equiv.piSplitAt s J (Function.update c s i)=(i,(Equiv.piSplitAt s J c).2):=by
  apply Prod.ext
  · exact Function.update_self _ _ _
  · funext t
    exact Function.update_of_ne t.property _ _

lemma london_tensor_combine_update (s:S)(i j:J s)(r:(t:{t:S // t≠s})→J t.val):
    Function.update ((Equiv.piSplitAt s J).symm (i,r)) s j=(Equiv.piSplitAt s J).symm (j,r):=by
  apply (Equiv.piSplitAt s J).injective
  rw [london_tensor_split_update,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma london_tensor_combine_site (s:S)(i:J s)(r:(t:{t:S // t≠s})→J t.val):
    (Equiv.piSplitAt s J).symm (i,r) s=i:=by
  exact congrArg Prod.fst ((Equiv.piSplitAt s J).apply_symm_apply (i,r))

lemma london_tensor_site_sum (s:S)(f:((s:S)→J s)→ℝ):
    (∑c:((s:S)→J s),f c)=∑r:((t:{t:S // t≠s})→J t.val),∑i:J s,f ((Equiv.piSplitAt s J).symm (i,r)):=by
  calc
    _=∑p:J s×((t:{t:S // t≠s})→J t.val),f ((Equiv.piSplitAt s J).symm p):=
      Fintype.sum_equiv (Equiv.piSplitAt s J) _ _ (fun c=>congrArg f ((Equiv.piSplitAt s J).symm_apply_apply c).symm)
    _=_:=by rw [Fintype.sum_prod_type,Finset.sum_comm]

/-- The exact one-site lift is a matrix tensor identity, in the real
finite coefficient Hilbert space with all spectator coordinates retained. -/
theorem actual_london_finite_tensor_site_adjoint (s:S)(A:J s→J s→ℝ)
    (u v:EuclideanSpace ℝ ((s:S)→J s)):
    ⟪u,londonFiniteTensorSiteOperator J s A v⟫_ℝ=
      ⟪londonFiniteTensorSiteOperator J s (fun i j=>A j i) u,v⟫_ℝ:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [RCLike.inner_apply,RCLike.conj_to_real]
  simp_rw [london_finite_tensor_site_operator_apply]
  rw [london_tensor_site_sum J s,london_tensor_site_sum J s]
  apply Finset.sum_congr rfl;intro r _
  simp only [london_tensor_combine_site,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  rw [london_tensor_combine_update J s j i r,london_tensor_combine_update J s i j r]
  ring

/-- Operators on different physical sites commute as genuine finite
tensor actions, not as a hypothesized bosonic CCR. -/
theorem actual_london_finite_tensor_site_commute (s t:S)(hst:s≠t)(A:J s→J s→ℝ)(B:J t→J t→ℝ)
    (v:EuclideanSpace ℝ ((s:S)→J s)):
    londonFiniteTensorSiteOperator J s A (londonFiniteTensorSiteOperator J t B v)=
      londonFiniteTensorSiteOperator J t B (londonFiniteTensorSiteOperator J s A v):=by
  apply PiLp.ext
  intro c
  change londonFiniteTensorSiteOperator J s A (londonFiniteTensorSiteOperator J t B v) c=_
  change _=londonFiniteTensorSiteOperator J t B (londonFiniteTensorSiteOperator J s A v) c
  simp_rw [london_finite_tensor_site_operator_apply,Function.update_of_ne hst,Function.update_of_ne (Ne.symm hst),Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  rw [Function.update_comm hst i j]
  ring

/-- A one-site matrix norm bound survives tensoring by the identity,
independently of the number and dimensions of all spectators. -/
theorem actual_london_finite_tensor_site_norm (s:S)(A:J s→J s→ℝ){C:ℝ}(hC:0≤C)
    (hA:∀f:J s→ℝ,(∑i:J s,(∑j:J s,A i j*f j)^2)≤C^2*∑i:J s,(f i)^2)
    (v:EuclideanSpace ℝ ((s:S)→J s)):
    ‖londonFiniteTensorSiteOperator J s A v‖≤C*‖v‖:=by
  have H:‖londonFiniteTensorSiteOperator J s A v‖^2≤(C*‖v‖)^2:=by
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    simp_rw [london_finite_tensor_site_operator_apply]
    rw [london_tensor_site_sum J s,london_tensor_site_sum J s,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    simp only [london_tensor_combine_site]
    convert hA (fun i=>v ((Equiv.piSplitAt s J).symm (i,r))) using 1
    apply Finset.sum_congr rfl;intro i _
    congr 1
    apply Finset.sum_congr rfl;intro j _
    rw [london_tensor_combine_update J s i j r]
  nlinarith only [H,norm_nonneg (londonFiniteTensorSiteOperator J s A v),mul_nonneg hC (norm_nonneg v)]

lemma london_finite_tensor_site_compose (s:S)(A B:J s→J s→ℝ)(v:EuclideanSpace ℝ ((s:S)→J s)):
    londonFiniteTensorSiteOperator J s A (londonFiniteTensorSiteOperator J s B v)=
      londonFiniteTensorSiteOperator J s (fun i k=>∑j:J s,A i j*B j k) v:=by
  apply PiLp.ext
  intro c
  change londonFiniteTensorSiteOperator J s A (londonFiniteTensorSiteOperator J s B v) c=_
  change _=londonFiniteTensorSiteOperator J s (fun i k=>∑j:J s,A i j*B j k) v c
  simp only [london_finite_tensor_site_operator_apply,Function.update_self,Function.update_idem,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro i _
  rw [Function.update_idem i j c]
  ring

#print axioms actual_london_finite_tensor_site_adjoint
#print axioms actual_london_finite_tensor_site_commute
#print axioms actual_london_finite_tensor_site_norm
end
end LondonLower
