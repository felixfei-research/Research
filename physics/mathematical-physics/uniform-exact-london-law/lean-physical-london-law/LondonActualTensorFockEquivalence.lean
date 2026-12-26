import LondonActualTensorPhysicalDipoleReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

def londonTensorToOccupation (c:(s:S)→Option (I s)):LondonSiteOccupation (fun i:Σs:S,I s=>i.1):=
  ⟨fun s=>Option.map (Sigma.mk s) (c s),by
    intro s i h
    cases H:c s with
    | none=>simp [H] at h
    | some j=>
      simp [H] at h
      exact (congrArg Sigma.fst h).symm⟩

def londonOccupationToTensor (c:LondonSiteOccupation (fun i:Σs:S,I s=>i.1))(s:S):Option (I s):=
  match h:c.val s with
  | none=>none
  | some i=>some (cast (congrArg I (c.property s i h)) i.2)

lemma london_tensor_occupation_eq_none (c:(s:S)→Option (I s))(s:S):
    (londonTensorToOccupation I c).val s=none ↔ c s=none:=by
  cases H:c s <;> simp [londonTensorToOccupation,H]

lemma london_tensor_occupation_eq_some (c:(s:S)→Option (I s))(s:S)(i:I s):
    (londonTensorToOccupation I c).val s=some (Sigma.mk s i) ↔ c s=some i:=by
  cases H:c s <;> simp [londonTensorToOccupation,H]

/-- Dependent local mode bases and the hard-core Fock site occupations
are exactly equivalent, including sites with different numbers of
Galerkin modes. No artificial padding is needed. -/
def londonTensorOccupationEquiv:((s:S)→Option (I s))≃LondonSiteOccupation (fun i:Σs:S,I s=>i.1) where
  toFun:=londonTensorToOccupation I
  invFun:=londonOccupationToTensor I
  left_inv:=by
    intro c
    funext s
    unfold londonOccupationToTensor
    split
    · rename_i h
      exact ((london_tensor_occupation_eq_none I c s).mp h).symm
    · rename_i j h
      cases H:c s with
      | none=>simp [londonTensorToOccupation,H] at h
      | some i=>
        have hJ:j=Sigma.mk s i:=by
          simpa [londonTensorToOccupation,H] using h.symm
        subst j
        rfl
  right_inv:=by
    intro c
    apply Subtype.ext
    funext s
    change Option.map (Sigma.mk s) (londonOccupationToTensor I c s)=c.val s
    unfold londonOccupationToTensor
    split
    · rename_i h
      exact h.symm
    · rename_i i h
      have H:=c.property s i h
      rcases i with ⟨t,j⟩
      change t=s at H
      subst t
      exact h.symm

lemma london_tensor_occupation_excite_pair (c:(s:S)→Option (I s))(s t:S)(hst:s≠t)(i:I s)(j:I t):
    londonTensorToOccupation I (Function.update (Function.update c s (some i)) t (some j))=
      londonSiteExcitePair (fun i:Σs:S,I s=>i.1) (londonTensorToOccupation I c) (Sigma.mk s i) (Sigma.mk t j) hst:=by
  apply Subtype.ext
  funext k
  change Option.map (Sigma.mk k) (Function.update (Function.update c s (some i)) t (some j) k)=
    Function.update (Function.update (londonTensorToOccupation I c).val s (some (Sigma.mk s i))) t (some (Sigma.mk t j)) k
  by_cases hk:k=t
  · subst k;rw [Function.update_self,Function.update_self];rfl
  · rw [Function.update_of_ne hk,Function.update_of_ne hk]
    by_cases hk':k=s
    · subst k;rw [Function.update_self,Function.update_self];rfl
    · rw [Function.update_of_ne hk',Function.update_of_ne hk']
      rfl

/-- The Fock free energy is literally the diagonal physical local
tensor form in arbitrary site-dependent finite mode families. -/
theorem actual_london_tensor_fock_energy (a:(s:S)→I s→ℝ)(v:EuclideanSpace ℝ ((s:S)→Option (I s))):
    let home:=fun i:Σs:S,I s=>i.1
    let F:=fun c:LondonSiteOccupation home=>v ((londonTensorOccupationEquiv I).symm c)
    euclidSq F=‖v‖^2 ∧ londonSiteFreeEnergy home F (fun i=>a i.1 i.2)=londonTensorFreeEnergy I a v:=by
  intro home F
  have hF(c:(s:S)→Option (I s)):F (londonTensorToOccupation I c)=v c:=
    congrArg v ((londonTensorOccupationEquiv I).symm_apply_apply c)
  constructor
  · rw [EuclideanSpace.norm_sq_eq]
    unfold euclidSq
    simp only [Real.norm_eq_abs,sq_abs]
    exact Fintype.sum_equiv (londonTensorOccupationEquiv I).symm _ _ (fun c=>rfl)
  · unfold londonSiteFreeEnergy londonTensorFreeEnergy
    symm
    apply Fintype.sum_equiv (londonTensorOccupationEquiv I)
    intro c
    change (∑s:S,(c s).elim 0 (a s))*v c^2=
      (∑i:Σs:S,I s,if (londonTensorToOccupation I c).val (home i)=some i then a i.1 i.2 else 0)*F (londonTensorToOccupation I c)^2
    rw [hF,Fintype.sum_sigma]
    congr 1
    apply Finset.sum_congr rfl;intro s _
    change (c s).elim 0 (a s)=∑i:I s,if (londonTensorToOccupation I c).val s=some (Sigma.mk s i) then a s i else 0
    simp only [london_tensor_occupation_eq_some]
    cases hc:c s with
    | none=>simp
    | some i=>simp [Finset.sum_ite_eq]

#print axioms actual_london_tensor_fock_energy
end
end LondonLower
