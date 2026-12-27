import ScottIonicProductOrthogonality

namespace ScottKinetic
noncomputable section
open Filter Set
open scoped InnerProductSpace Topology BigOperators LinearPMap ComplexConjugate
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {G:Type*}[Group G][Fintype G]
variable (U:G→H≃ₗᵢ[ℂ] H)(χ:G→ℂ)
set_option maxHeartbeats 1500000

theorem character_nonoverlap_pair (χreal:∀ g,conj (χ g)=χ g)(χsq:∀ g,χ g*χ g=1)
    (S:Finset G)(x y:H)(hS:∀ g∈S,U g x=χ g • x)
    (hZ:∀ g∉S,⟪U g x,y⟫_ℂ=0):
    ⟪characterAverage U χ x,y⟫_ℂ=((S.card:ℝ)/(Fintype.card G:ℝ):ℝ) • ⟪x,y⟫_ℂ:=by
  classical
  rw [character_average_apply,inner_smul_left,sum_inner,Complex.conj_inv,Complex.conj_natCast]
  have hs (g:G)(hg:g∈S):⟪χ g • U g x,y⟫_ℂ=⟪x,y⟫_ℂ:=by
    rw [hS g hg,smul_smul,χsq,one_smul]
  have hz (g:G)(hg:g∉S):⟪χ g • U g x,y⟫_ℂ=0:=by rw [inner_smul_left,hZ g hg,mul_zero]
  have he:(∑ g:G,⟪χ g • U g x,y⟫_ℂ)=∑ g∈S,⟪χ g • U g x,y⟫_ℂ:=
    (Finset.sum_subset (Finset.subset_univ S) (fun g _ hg=>hz g hg)).symm
  rw [he,Finset.sum_congr rfl hs,Finset.sum_const,nsmul_eq_mul]
  rw [Complex.real_smul]
  push_cast
  ring

/-- Projection of a labeled product with disjoint non-stabilizer overlaps
 preserves the Rayleigh energy after actual normalization. The stabilizer
 need not be counted exactly; its nonempty finite weight cancels. -/
theorem normalized_nonoverlap_character_trial
    (hmul:∀ g h x,U (g*h) x=U g (U h x))
    (hχmul:∀ g h,χ (g*h)=χ g*χ h)(hχsq:∀ g,χ g*χ g=1)(hχreal:∀ g,conj (χ g)=χ g)
    (A:H→ₗ.[ℂ] H)(hdom:∀ g (x:A.domain),U g (x:H)∈A.domain)
    (hcomm:∀ g (x:A.domain),A ⟨U g (x:H),hdom g x⟩=U g (A x))
    (S:Finset G)(hS: S.Nonempty)(x:A.domain)(hn:‖(x:H)‖=1)
    (hfix:∀ g∈S,U g (x:H)=χ g • (x:H))
    (hmass:∀ g∉S,⟪U g (x:H),(x:H)⟫_ℂ=0)
    (henergy:∀ g∉S,⟪U g (x:H),A x⟫_ℂ=0):
    ∃ q:A.domain,(q:H)∈characterSector U χ ∧ ‖(q:H)‖=1 ∧
      (⟪(q:H),A q⟫_ℂ).re=(⟪(x:H),A x⟫_ℂ).re:=by
  let P:=characterAverage U χ
  let p:=symmetryDomainAverage U χ A hdom x
  let c:ℝ:=(S.card:ℝ)/(Fintype.card G:ℝ)
  have hc:0<c:=div_pos (by exact_mod_cast hS.card_pos) (by exact_mod_cast Fintype.card_pos)
  have hp:(p:H)=P (x:H):=symmetry_domain_average_coe U χ A hdom x
  have hAp:A p=P (A x):=symmetry_average_commute U χ A hdom hcomm x
  have hproj:(p:H)∈characterSector U χ:=by rw [hp];exact character_average_mem U χ hmul hχmul hχsq _
  have hnorm:‖(p:H)‖^2=c:=by
    have h:=character_nonoverlap_pair U χ hχreal hχsq S (x:H) (x:H) hfix hmass
    rw [inner_self_eq_norm_sq_to_K,hn] at h
    norm_num at h
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),hp]
    rw [←character_average_symmetric U χ hmul hχmul hχsq hχreal,
      character_average_idempotent U χ hmul hχmul hχsq,h]
    simp [c,Complex.smul_re]
  have hp0:0<‖(p:H)‖:=by
    have h:0<‖(p:H)‖^2:=hnorm ▸ hc
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hh;rw [←hh] at h;norm_num at h)
  have he:(⟪(p:H),A p⟫_ℂ).re=c*(⟪(x:H),A x⟫_ℂ).re:=by
    rw [hp,hAp,←character_average_symmetric U χ hmul hχmul hχsq hχreal,
      character_average_idempotent U χ hmul hχmul hχsq,
      character_nonoverlap_pair U χ hχreal hχsq S (x:H) (A x) hfix henergy]
    simp [c,Complex.smul_re]
  let a:ℂ:=(‖(p:H)‖:ℂ)⁻¹
  let q:A.domain:=a • p
  refine ⟨q,?_,?_,?_⟩
  · exact (characterSector U χ).smul_mem a hproj
  · change ‖a • (p:H)‖=1
    rw [norm_smul,show ‖a‖=‖(p:H)‖⁻¹ by simp [a],inv_mul_cancel₀ hp0.ne']
  · change (⟪a • (p:H),A.toFun (a • p)⟫_ℂ).re=_
    rw [map_smul,inner_smul_left,inner_smul_right]
    have ha:a=(‖(p:H)‖⁻¹:ℝ):=by simp [a]
    rw [ha,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,Complex.re_ofReal_mul]
    have hh:‖(p:H)‖⁻¹*‖(p:H)‖⁻¹=(‖(p:H)‖^2)⁻¹:=by ring
    change (‖(p:H)‖⁻¹*‖(p:H)‖⁻¹)*(⟪(p:H),A p⟫_ℂ).re=_
    rw [hh,hnorm,he,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

end
end ScottKinetic
#print axioms ScottKinetic.character_nonoverlap_pair
#print axioms ScottKinetic.normalized_nonoverlap_character_trial
