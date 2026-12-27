import ScottIonicProductUpper

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
set_option maxHeartbeats 2000000

def succNonzeroEquiv : Fin n≃{i:Fin (n+1)//i≠0}:=
  Equiv.ofBijective (fun i=>⟨i.succ,Fin.succ_ne_zero _⟩)
    ⟨fun i j h=>Fin.succ_injective _ (congrArg Subtype.val h),fun x=>by
      obtain ⟨j,hj⟩:=Fin.exists_succ_eq.mpr x.prop
      exact ⟨j,Subtype.ext hj⟩⟩

theorem perm_nonzero_invariant (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0)(i:Fin (n+1)):
    σ i≠0↔i≠0:=by
  constructor
  · intro h hi;exact h (hi ▸ hσ)
  · intro h hi;exact h (σ.injective (hi.trans hσ.symm))

def ionRestrPerm (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0):Equiv.Perm (Fin n):=
  (succNonzeroEquiv (n:=n)).symm.permCongr (σ.subtypePerm (perm_nonzero_invariant σ hσ))

theorem ion_restr_perm_succ (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0)(i:Fin n):
    (ionRestrPerm σ hσ i).succ=σ i.succ:=by
  unfold ionRestrPerm
  change ((succNonzeroEquiv (n:=n))
    ((succNonzeroEquiv (n:=n)).symm ((σ.subtypePerm (perm_nonzero_invariant σ hσ)) ((succNonzeroEquiv (n:=n)) i)))).val=_
  rw [Equiv.apply_symm_apply]
  rfl

theorem ion_restr_perm_sign (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0):
    electronSign (ionRestrPerm σ hσ)=electronSign σ:=by
  unfold electronSign ionRestrPerm
  rw [Equiv.Perm.sign_permCongr,Equiv.Perm.sign_subtypePerm]
  intro i hi h
  apply hi
  rw [h,hσ]

theorem tagged_exchange_left (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0)(x:Space ((k+3)+3)):
    (physicalCoordinateSplit e (electronCoordinateExchange (tagProductIndex e idx) σ x)).1=
      electronCoordinateExchange idx (ionRestrPerm σ hσ) (physicalCoordinateSplit e x).1:=by
  ext j
  obtain ⟨⟨i,a⟩,rfl⟩:=idx.symm.surjective j
  rw [split_left_apply]
  rw [←tag_product_index_succ e idx i a,electron_coordinate_exchange_apply,←ion_restr_perm_succ σ hσ i,
    tag_product_index_succ,electron_coordinate_exchange_apply,split_left_apply]

theorem tagged_exchange_right (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0)(x:Space ((k+3)+3)):
    (physicalCoordinateSplit e (electronCoordinateExchange (tagProductIndex e idx) σ x)).2=(physicalCoordinateSplit e x).2:=by
  rw [←tag_product_position_zero e idx,←tag_product_position_zero e idx,electron_position_exchange,hσ]

theorem spin_tag_stabilizer (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0)(t:Fin s)(v:SpinSpace n s):
    electronSpinExchange σ (spinTagEmbed t v)=spinTagEmbed t (electronSpinExchange (ionRestrPerm σ hσ) v):=by
  ext label
  rw [electron_spin_exchange_apply]
  change (if (label ∘ σ) 0=t then v (fun i=>(label ∘ σ) i.succ) else 0)=
    (if label 0=t then electronSpinExchange (ionRestrPerm σ hσ) v (fun i=>label i.succ) else 0)
  simp only [Function.comp_apply,hσ,electron_spin_exchange_apply]
  congr 1
  apply congrArg (fun f=>v f)
  funext i
  change label (σ i.succ)=label ((ionRestrPerm σ hσ i).succ)
  rw [ion_restr_perm_succ]

theorem fermionic_smooth_field_pointwise (idx:Fin (k+3)≃Fin n×Fin 3)(φ:Space (k+3)→SpinSpace n s)
    (hφ:ContDiff ℝ 0 φ)(hs:HasCompactSupport φ)
    (ha:compactSmoothL2 φ hφ hs∈fermionicSector idx)(σ:Equiv.Perm (Fin n))(y:Space (k+3)):
    electronSpinExchange σ (φ (electronCoordinateExchange idx σ y))=electronSign σ • φ y:=by
  let u:=compactSmoothL2 φ hφ hs
  have hu:(u:Space (k+3)→SpinSpace n s)=ᵐ[volume] φ:=MemLp.coeFn_toLp (hφ.continuous.memLp_of_hasCompactSupport hs)
  have ha':electronExchange idx σ u=electronSign σ • u:=ha σ
  have h: (fun y=>electronSpinExchange σ (φ (electronCoordinateExchange idx σ y)))=ᵐ[volume] (fun y=>electronSign σ • φ y):=by
    have hh:=electron_exchange_ae idx σ u
    rw [ha'] at hh
    filter_upwards [hh,Lp.coeFn_smul (electronSign σ) u,hu,
      (electronCoordinateExchange idx σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu] with x h1 h2 h3 h4
    rw [h2,Pi.smul_apply,h3] at h1
    change u (electronCoordinateExchange idx σ x)=φ (electronCoordinateExchange idx σ x) at h4
    rw [h4] at h1
    exact h1.symm
  have hC:Continuous (fun y=>electronSpinExchange σ (φ (electronCoordinateExchange idx σ y))):=
    (electronSpinExchange σ).continuous.comp (hφ.continuous.comp (electronCoordinateExchange idx σ).continuous)
  exact congrFun ((hC.ae_eq_iff_eq volume (continuous_const.smul hφ.continuous)).mp h) y

theorem tagged_product_stabilizer_field (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(φ:Space (k+3)→SpinSpace n s)
    (hφ:ContDiff ℝ 0 φ)(hφS:HasCompactSupport φ)
    (ha:compactSmoothL2 φ hφ hφS∈fermionicSector idx)(f:Space 3→ℂ)
    (σ:Equiv.Perm (Fin (n+1)))(hσ:σ 0=0)(x:Space ((k+3)+3)):
    electronSpinExchange σ (taggedProductField e t φ f (electronCoordinateExchange (tagProductIndex e idx) σ x))=
      electronSign σ • taggedProductField e t φ f x:=by
  unfold taggedProductField
  rw [tagged_exchange_left e idx σ hσ,tagged_exchange_right e idx σ hσ,map_smul,
    spin_tag_stabilizer σ hσ t,fermionic_smooth_field_pointwise idx φ hφ hφS ha,
    ion_restr_perm_sign σ hσ,map_smul,smul_comm]

end
end ScottKinetic
#print axioms ScottKinetic.ion_restr_perm_sign
#print axioms ScottKinetic.tagged_exchange_left
#print axioms ScottKinetic.spin_tag_stabilizer
#print axioms ScottKinetic.fermionic_smooth_field_pointwise
#print axioms ScottKinetic.tagged_product_stabilizer_field
