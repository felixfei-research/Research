import ScottActualSpectatorFreeFiber

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {n s:ℕ}
set_option maxHeartbeats 1500000

/-- Every ionic permutation extends to the actual full electron set with
the distinguished electron fixed. -/
def extendIonPerm (τ:Equiv.Perm (Fin n)):Equiv.Perm (Fin (n+1)) where
  toFun:=Fin.cases 0 (fun i=>(τ i).succ)
  invFun:=Fin.cases 0 (fun i=>(τ.symm i).succ)
  left_inv x:=by
    induction x using Fin.cases with
    | zero=>rfl
    | succ i=>simp
  right_inv x:=by
    induction x using Fin.cases with
    | zero=>rfl
    | succ i=>simp

theorem extend_ion_perm_zero (τ:Equiv.Perm (Fin n)):extendIonPerm τ 0=0:=rfl

theorem extend_ion_perm_succ (τ:Equiv.Perm (Fin n))(i:Fin n):
    extendIonPerm τ i.succ=(τ i).succ:=rfl

theorem extend_ion_perm_restr (τ:Equiv.Perm (Fin n)):
    ionRestrPerm (extendIonPerm τ) (extend_ion_perm_zero τ)=τ:=by
  apply Equiv.ext
  intro i
  apply Fin.succ_injective n
  rw [ion_restr_perm_succ,extend_ion_perm_succ]

theorem extend_ion_perm_sign (τ:Equiv.Perm (Fin n)):
    electronSign (extendIonPerm τ)=electronSign τ:=by
  rw [←ion_restr_perm_sign (extendIonPerm τ) (extend_ion_perm_zero τ),extend_ion_perm_restr]

def spinTagSelectLinear (t:Fin s):SpinSpace (n+1) s→ₗ[ℂ] SpinSpace n s where
  toFun v:=WithLp.toLp 2 (fun label=>v (Fin.cons t label))
  map_add' u v:=by ext label;rfl
  map_smul' z v:=by ext label;rfl

def spinTagSelect (t:Fin s):SpinSpace (n+1) s→L[ℂ] SpinSpace n s:=
  (spinTagSelectLinear t).toContinuousLinearMap

theorem spin_tag_select_apply (t:Fin s)(v:SpinSpace (n+1) s)(label:Fin n→Fin s):
    spinTagSelect t v label=v (Fin.cons t label):=rfl

/-- The tag spin decomposition uses all labels exactly once and
preserves the squared Hilbert norm. -/
theorem spin_tag_select_sum_norm_sq (v:SpinSpace (n+1) s):
    (∑ t:Fin s,‖spinTagSelect t v‖^2)=‖v‖^2:=by
  simp only [EuclideanSpace.norm_sq_eq,spin_tag_select_apply]
  calc
    _=(∑ p:Fin s×(Fin n→Fin s),‖v (Fin.cons p.1 p.2)‖^2):=(Fintype.sum_prod_type _).symm
    _=_:=Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (n+1)=>Fin s)) _ _ (fun _=>rfl)

theorem spin_tag_select_contract (t:Fin s)(v:SpinSpace (n+1) s):
    ‖spinTagSelect t v‖≤‖v‖:=by
  have h:‖spinTagSelect t v‖^2≤‖v‖^2:=by
    rw [←spin_tag_select_sum_norm_sq]
    exact Finset.single_le_sum (fun (z:Fin s) _=>sq_nonneg ‖spinTagSelect z v‖) (Finset.mem_univ t)
  nlinarith [norm_nonneg (spinTagSelect t v),norm_nonneg v]

theorem spin_tag_select_exchange (τ:Equiv.Perm (Fin n))(t:Fin s)(v:SpinSpace (n+1) s):
    spinTagSelect t (electronSpinExchange (extendIonPerm τ) v)=
      electronSpinExchange τ (spinTagSelect t v):=by
  ext label
  rw [spin_tag_select_apply,electron_spin_exchange_apply,electron_spin_exchange_apply,spin_tag_select_apply]
  congr 1
  funext i
  induction i using Fin.cases with
  | zero=>simp [Function.comp_def,extend_ion_perm_zero]
  | succ i=>simp [Function.comp_def,extend_ion_perm_succ]

end
end ScottKinetic
#print axioms ScottKinetic.extend_ion_perm_sign
#print axioms ScottKinetic.spin_tag_select_sum_norm_sq
#print axioms ScottKinetic.spin_tag_select_contract
#print axioms ScottKinetic.spin_tag_select_exchange
