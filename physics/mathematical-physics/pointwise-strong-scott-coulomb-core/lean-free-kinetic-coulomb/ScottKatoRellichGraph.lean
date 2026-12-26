import ScottSpectatorYosida

namespace ScottFourier
noncomputable section
open Filter Set
open scoped ComplexConjugate InnerProductSpace Topology LinearPMap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectatorPerturbation (A:H→ₗ.[ℂ] H)(V:A.domain→ₗ[ℂ] H):H→ₗ.[ℂ] H where
  domain:=A.domain
  toFun:=A.toFun+V

lemma spectator_shift_A_lower (A:H→ₗ.[ℂ] H)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(u:A.domain): t*‖A u‖≤‖spectatorShift A t u‖:=by
  have h:=re_inner_le_norm (𝕜:=ℂ) (A u) (spectatorShift A t u)
  change (⟪A u,spectatorShift A t u⟫_ℂ).re ≤ _ at h
  rw [spectator_shift_apply,inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have hsym:(⟪A u,(u:H)⟫_ℂ).re=(⟪(u:H),A u⟫_ℂ).re:=inner_re_symm (𝕜:=ℂ) _ _
  have hnorm:(⟪A u,A u⟫_ℂ).re=‖A u‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (A u)).symm
  rw [hsym,hnorm] at h
  rw [spectator_shift_apply]
  by_contra! hn
  have hApos:0<‖A u‖:=by nlinarith [norm_nonneg (A u),norm_nonneg ((u:H)+(t:ℂ) • A u)]
  have hh:=mul_pos hApos (sub_pos.mpr hn)
  nlinarith [hpos u]

def spectatorRelativeCorrection (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (V:A.domain→ₗ[ℂ] H) {a b:ℝ}(ha:0≤a)(hb:0≤b)
    (hrel:∀ u:A.domain, ‖V u‖≤a*‖A u‖+b*‖(u:H)‖)
    (t:ℝ)(ht:0<t):H→L[ℂ] H:=
  LinearMap.mkContinuous ((t:ℂ) • (V ∘ₗ (spectatorShiftEquiv A hA hpos t ht).symm.toLinearMap))
    (a+t*b) (fun x=>by
      let u: A.domain := (spectatorShiftEquiv A hA hpos t ht).symm x
      have hu:spectatorShift A t u=x:=(spectatorShiftEquiv A hA hpos t ht).apply_symm_apply x
      change ‖(t:ℂ) • V u‖≤_
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      have h1:=spectator_shift_lower A hpos ht u
      have h2:=spectator_shift_A_lower A hpos ht u
      rw [hu] at h1 h2
      calc
        _≤t*(a*‖A u‖+b*‖(u:H)‖):=mul_le_mul_of_nonneg_left (hrel u) ht.le
        _=a*(t*‖A u‖)+(t*b)*‖(u:H)‖:=by ring
        _≤a*‖x‖+(t*b)*‖x‖:=add_le_add (mul_le_mul_of_nonneg_left h2 ha)
          (mul_le_mul_of_nonneg_left h1 (mul_nonneg ht.le hb))
        _=_:=by ring)

theorem spectator_relative_correction_norm (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (V:A.domain→ₗ[ℂ] H) {a b:ℝ}(ha:0≤a)(hb:0≤b)
    (hrel:∀ u:A.domain, ‖V u‖≤a*‖A u‖+b*‖(u:H)‖)
    {t:ℝ}(ht:0<t):‖spectatorRelativeCorrection A hA hpos V ha hb hrel t ht‖≤a+t*b:=by
  unfold spectatorRelativeCorrection
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

set_option maxHeartbeats 1000000 in
/-- A symmetric relatively A-bounded perturbation with relative bound below
one has a surjective positive-real shifted graph, via its actual resolvent. -/
theorem spectator_perturbed_shift_surjective (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (V:A.domain→ₗ[ℂ] H) {a b:ℝ}(ha:0≤a)(hb:0≤b)
    (hrel:∀ u:A.domain, ‖V u‖≤a*‖A u‖+b*‖(u:H)‖)
    {t:ℝ}(ht:0<t)(htb:a+t*b<1):
    Function.Surjective (spectatorShift (spectatorPerturbation A V) t):=by
  let C:=spectatorRelativeCorrection A hA hpos V ha hb hrel t ht
  have hC:‖-C‖<1:=by rw [norm_neg];exact (spectator_relative_correction_norm A hA hpos V ha hb hrel ht).trans_lt htb
  have hUnit:IsUnit (1+C):=by simpa using isUnit_one_sub_of_norm_lt_one hC
  intro x
  obtain ⟨v,hv⟩:=hUnit
  let y:= (↑v⁻¹:H→L[ℂ] H) x
  have he:(1+C) y=x:=by
    rw [←hv]
    change ((↑v:H→L[ℂ] H)*(↑v⁻¹:H→L[ℂ] H)) x=x
    simp
  let u:= (spectatorShiftEquiv A hA hpos t ht).symm y
  have hu:spectatorShift A t u=y:=(spectatorShiftEquiv A hA hpos t ht).apply_symm_apply y
  have hc:C y=(t:ℂ) • V u:=rfl
  change y+C y=x at he
  rw [hc,←hu,spectator_shift_apply] at he
  refine ⟨u,?_⟩
  change (u:H)+(t:ℂ) • (A u+V u)=x
  rw [smul_add,←add_assoc]
  exact he

theorem symmetric_surjective_shift_selfadjoint (B:H→ₗ.[ℂ] H)
    (hD:Dense (B.domain:Set H))(hSym:B.IsFormalAdjoint B)
    {t:ℝ}(ht:0<t)(hs:Function.Surjective (spectatorShift B t)):
    IsSelfAdjoint B:=by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (LinearPMap.IsFormalAdjoint.le_adjoint hD hSym)
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,w⟩ hx
  obtain ⟨y,hy⟩:=B.adjoint.mem_graph_iff.mp hx
  change (y:H)=x ∧ B.adjoint y=w at hy
  obtain ⟨u,hu⟩:=hs (x+(t:ℂ) • w)
  have hPair (v:B.domain):⟪x-(u:H),spectatorShift B t v⟫_ℂ=0:=by
    have hyy:=LinearPMap.adjoint_isFormalAdjoint hD y v
    rw [hy.1,hy.2] at hyy
    rw [spectator_shift_apply,inner_add_right,inner_smul_right,inner_sub_left,inner_sub_left]
    rw [←hyy,←hSym u v]
    have he: x+(t:ℂ) • w=(u:H)+(t:ℂ) • B u:=by rw [←hu,spectator_shift_apply]
    have h:=congrArg (fun z:H=>⟪z,(v:H)⟫_ℂ) he
    simp only [inner_add_left,inner_smul_left,Complex.conj_ofReal] at h
    linear_combination h
  obtain ⟨v,hv⟩:=hs (x-(u:H))
  have hh:=hPair v
  rw [hv,inner_self_eq_zero] at hh
  have he:x=(u:H):=sub_eq_zero.mp hh
  have hw:B u=w:=by
    rw [spectator_shift_apply,he] at hu
    have hsm: (t:ℂ) • B u=(t:ℂ) • w:=add_left_cancel hu
    have hsm' := congrArg (fun z:H=>(t:ℂ)⁻¹ • z) hsm
    change (t:ℂ)⁻¹ • ((t:ℂ) • B u)=(t:ℂ)⁻¹ • ((t:ℂ) • w) at hsm'
    rw [smul_smul,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_smul,one_smul] at hsm'
    exact hsm'
  exact B.mem_graph_iff.mpr ⟨u,he.symm,hw⟩

theorem actual_kato_rellich_positive_base (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (V:A.domain→ₗ[ℂ] H)
    (hV:∀ u v:A.domain,⟪V u,(v:H)⟫_ℂ=⟪(u:H),V v⟫_ℂ)
    {a b:ℝ}(ha:0≤a)(ha1:a<1)(hb:0≤b)
    (hrel:∀ u:A.domain, ‖V u‖≤a*‖A u‖+b*‖(u:H)‖):
    IsSelfAdjoint (spectatorPerturbation A V):=by
  let t:ℝ := (1-a)/(2*(b+1))
  have ht:0<t:=div_pos (sub_pos.mpr ha1) (by positivity)
  have htb:a+t*b<1:=by
    have h1:0<2*(b+1):=by positivity
    dsimp [t]
    rw [div_mul_eq_mul_div,←lt_sub_iff_add_lt']
    apply (div_lt_iff₀ h1).mpr
    nlinarith [mul_pos (sub_pos.mpr ha1) (show 0<b+2 by linarith)]
  have hs:=spectator_perturbed_shift_surjective A hA hpos V ha hb hrel ht htb
  have hD:Dense ((spectatorPerturbation A V).domain:Set H):=hA.dense_domain
  have hAs:A.IsFormalAdjoint A:=by
    have hh:=LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at hh
    exact hh
  have hsym:(spectatorPerturbation A V).IsFormalAdjoint (spectatorPerturbation A V):=by
    intro u v
    change ⟪A u+V u,(v:H)⟫_ℂ=⟪(u:H),A v+V v⟫_ℂ
    rw [inner_add_left,inner_add_right,hAs u v,hV u v]
  exact symmetric_surjective_shift_selfadjoint _ hD hsym ht hs

end
end ScottFourier
#print axioms ScottFourier.spectator_perturbed_shift_surjective
#print axioms ScottFourier.symmetric_surjective_shift_selfadjoint
#print axioms ScottFourier.actual_kato_rellich_positive_base
