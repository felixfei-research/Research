import ScottFiniteSymmetrySector

namespace ScottKinetic
noncomputable section
open Filter Set
open scoped InnerProductSpace Topology BigOperators LinearPMap ComplexConjugate
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G:Type*} [Group G] [Fintype G]
variable (U:G→H≃ₗᵢ[ℂ] H)(χ:G→ℂ)
variable (A:H→ₗ.[ℂ] H)
variable (hdom:∀ g (x:A.domain),U g (x:H)∈A.domain)
variable (hcomm:∀ g (x:A.domain),A ⟨U g (x:H),hdom g x⟩=U g (A x))
local notation "K" => characterSector U χ
local notation "P" => characterAverage U χ

instance characterSectorComplete : CompleteSpace (K):=(character_sector_closed U χ).completeSpace_coe
set_option maxHeartbeats 1800000

def symmetryDomainMap (g:G):A.domain→ₗ[ℂ] A.domain:=
  (U g).toLinearEquiv.toLinearMap.comp A.domain.subtype |>.codRestrict _ (hdom g)

def symmetryDomainAverage : A.domain→ₗ[ℂ] A.domain:=
  (Fintype.card G:ℂ)⁻¹ • ∑ g,χ g • symmetryDomainMap U A hdom g

theorem symmetry_domain_average_coe (x:A.domain):
    (symmetryDomainAverage U χ A hdom x:H)=P (x:H):=by
  rw [character_average_apply]
  simp [symmetryDomainAverage,symmetryDomainMap,LinearMap.sum_apply,Submodule.coe_sum]

include hcomm in
theorem symmetry_average_commute (x:A.domain):
    A (symmetryDomainAverage U χ A hdom x)=P (A x):=by
  rw [character_average_apply]
  change A.toFun (symmetryDomainAverage U χ A hdom x)=_
  simp only [symmetryDomainAverage,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  congr 2
  funext g
  change χ g • A ⟨U g (x:H),hdom g x⟩=χ g • U g (A x)
  rw [hcomm]

include hdom hcomm in
theorem character_sector_invariant (x:A.domain)(hx:(x:H)∈K):A x∈K:=by
  intro g
  have he: (⟨U g (x:H),hdom g x⟩:A.domain)=χ g • x:=Subtype.ext (hx g)
  rw [←hcomm g x,he]
  exact A.toFun.map_smul _ _

include hdom hcomm in
/-- Exact restriction of the ambient self-adjoint graph to the finite
character sector. No new choice of a differential operator on the sector. -/
def characterRestrictedHamiltonian : K→ₗ.[ℂ] K where
  domain:=A.domain.comap (K).subtype
  toFun := LinearMap.codRestrict K
    (A.toFun.comp (((K).subtype.comp (A.domain.comap (K).subtype).subtype).codRestrict A.domain (fun x=>x.prop)))
    (fun x=>character_sector_invariant U χ A hdom hcomm ⟨((x:K):H),x.prop⟩ (x:K).prop)

theorem character_restricted_apply (x:(characterRestrictedHamiltonian U χ A hdom hcomm).domain):
    (characterRestrictedHamiltonian U χ A hdom hcomm x:H)=A ⟨((x:K):H),x.prop⟩:=rfl

variable (hmul:∀ g h x,U (g*h) x=U g (U h x))
variable (hχmul:∀ g h,χ (g*h)=χ g*χ h)(hχsq:∀ g,χ g*χ g=1)
variable (hχreal:∀ g,conj (χ g)=χ g)

include hmul hχmul hχsq in
theorem character_restricted_dense (hA:IsSelfAdjoint A):
    Dense ((characterRestrictedHamiltonian U χ A hdom hcomm).domain:Set K):=by
  let B:=characterRestrictedHamiltonian U χ A hdom hcomm
  let Q:H→K:=fun x=>⟨P x,character_average_mem U χ hmul hχmul hχsq x⟩
  have hQ:Continuous Q:=(P).continuous.subtype_mk _
  have hs:Function.Surjective Q:=fun y=>⟨(y:H),Subtype.ext (character_average_fixes U χ hχsq y)⟩
  have hd:=hs.denseRange.comp hA.dense_domain.denseRange_val hQ
  change Dense (Set.range (Q ∘ ((↑):A.domain→H))) at hd
  apply hd.mono
  intro x hx
  rcases hx with ⟨v,rfl⟩
  change P (v:H)∈A.domain
  rw [←symmetry_domain_average_coe U χ A hdom v]
  exact (symmetryDomainAverage U χ A hdom v).prop

include hmul hχmul hχsq hχreal in
/-- Reducing symmetry: the restriction is self-adjoint on its exact
intersection domain. The adjoint relation on the sector is extended by
the proved orthogonal character average to the full ambient graph. -/
theorem character_restricted_selfadjoint (hA:IsSelfAdjoint A):
    IsSelfAdjoint (characterRestrictedHamiltonian U χ A hdom hcomm):=by
  let B:=characterRestrictedHamiltonian U χ A hdom hcomm
  have hD:Dense (B.domain:Set K):=character_restricted_dense U χ A hdom hcomm hmul hχmul hχsq hA
  have hAs:A.IsFormalAdjoint A:=by
    have h:=LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hBs:B.IsFormalAdjoint B:=by
    intro u v
    change ⟪A ⟨((u:K):H),u.prop⟩,((v:K):H)⟫_ℂ=
      ⟪((u:K):H),A ⟨((v:K):H),v.prop⟩⟫_ℂ
    exact hAs ⟨((u:K):H),u.prop⟩ ⟨((v:K):H),v.prop⟩
  rw [show characterRestrictedHamiltonian U χ A hdom hcomm=B from rfl,LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (LinearPMap.IsFormalAdjoint.le_adjoint hD hBs)
  apply LinearPMap.le_of_le_graph
  rintro ⟨y,w⟩ hyw
  obtain ⟨v,hv⟩:=B.adjoint.mem_graph_iff.mp hyw
  change (v:K)=y ∧ B.adjoint v=w at hv
  have hp (x:A.domain):⟪(w:H),(x:H)⟫_ℂ=⟪(y:H),A x⟫_ℂ:=by
    let q:=symmetryDomainAverage U χ A hdom x
    let qK:K:=⟨(q:H),by rw [symmetry_domain_average_coe];exact character_average_mem U χ hmul hχmul hχsq _⟩
    let qb:B.domain:=⟨qK,q.prop⟩
    have hh:=LinearPMap.adjoint_isFormalAdjoint hD v qb
    rw [hv.1,hv.2] at hh
    change ⟪(w:H),(q:H)⟫_ℂ=⟪(y:H),A q⟫_ℂ at hh
    rw [symmetry_domain_average_coe,symmetry_average_commute U χ A hdom hcomm] at hh
    rw [←inner_conj_symm (w:H) (P (x:H)),←inner_conj_symm (y:H) (P (A x)),
      character_average_pair U χ hχreal (x:H) w,
      character_average_pair U χ hχreal (A x) y] at hh
    simpa only [inner_conj_symm] using hh
  have hyA:(y:H)∈A.adjoint.domain:=A.mem_adjoint_domain_of_exists _ ⟨(w:H),hp⟩
  have hAy:A.adjoint ⟨(y:H),hyA⟩=(w:H):=
    A.adjoint_apply_eq hA.dense_domain _ hp
  have hg:((y:H),(w:H))∈A.adjoint.graph:=A.adjoint.mem_graph_iff.mpr ⟨⟨(y:H),hyA⟩,rfl,hAy⟩
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hg
  obtain ⟨ay,hy,hw⟩:=A.mem_graph_iff.mp hg
  change (ay:H)=(y:H) at hy
  change A ay=(w:H) at hw
  have hyD:(y:H)∈A.domain:=hy ▸ ay.prop
  let byv:B.domain:=⟨y,hyD⟩
  have hey: (⟨(y:H),hyD⟩:A.domain)=ay:=Subtype.ext hy.symm
  refine B.mem_graph_iff.mpr ⟨byv,rfl,Subtype.ext ?_⟩
  change A ⟨(y:H),hyD⟩=(w:H)
  rw [hey,hw]

end
end ScottKinetic
#print axioms ScottKinetic.symmetry_domain_average_coe
#print axioms ScottKinetic.symmetry_average_commute
#print axioms ScottKinetic.character_sector_invariant
#print axioms ScottKinetic.character_restricted_selfadjoint
