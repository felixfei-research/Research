import ScottPositiveSelfAdjointResolvent

namespace ScottFourier
noncomputable section
open Filter
open scoped ComplexConjugate InnerProductSpace Topology LinearPMap

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectatorShiftEquiv (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (t:ℝ)(ht:0<t):A.domain≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective (spectatorShift A t)
    ⟨spectator_shift_injective A hpos ht,spectator_shift_surjective A hA hpos ht⟩

def spectatorResolvent (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (t:ℝ)(ht:0<t):H→L[ℂ] H :=
  LinearMap.mkContinuous (A.domain.subtype ∘ₗ (spectatorShiftEquiv A hA hpos t ht).symm.toLinearMap) 1
    (fun x=>by
      simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearEquiv.coe_coe,one_mul]
      have h:=spectator_shift_lower A hpos ht ((spectatorShiftEquiv A hA hpos t ht).symm x)
      change _≤‖spectatorShiftEquiv A hA hpos t ht _‖ at h
      simpa using h)

theorem spectator_resolvent_contract (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(x:H):‖spectatorResolvent A hA hpos t ht x‖≤‖x‖:=by
  change ‖((spectatorShiftEquiv A hA hpos t ht).symm x:H)‖≤‖x‖
  have h:=spectator_shift_lower A hpos ht ((spectatorShiftEquiv A hA hpos t ht).symm x)
  change _≤‖spectatorShiftEquiv A hA hpos t ht _‖ at h
  simpa using h

theorem spectator_resolvent_graph (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(u:A.domain):
    spectatorResolvent A hA hpos t ht ((u:H)+(t:ℂ) • A u)=(u:H):=by
  change ((spectatorShiftEquiv A hA hpos t ht).symm (spectatorShiftEquiv A hA hpos t ht u):H)=(u:H)
  simp

def spectatorYosida (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (t:ℝ)(ht:0<t):H→L[ℂ] H:=
  (t:ℂ)⁻¹ • (ContinuousLinearMap.id ℂ H-spectatorResolvent A hA hpos t ht)

theorem spectator_yosida_graph (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(u:A.domain):
    spectatorYosida A hA hpos t ht (u:H)=spectatorResolvent A hA hpos t ht (A u):=by
  let J:=spectatorResolvent A hA hpos t ht
  have he:=spectator_resolvent_graph A hA hpos ht u
  change J ((u:H)+(t:ℂ) • A u)=(u:H) at he
  rw [map_add,map_smul] at he
  change (t:ℂ)⁻¹ • ((u:H)-J (u:H))=J (A u)
  have hd:(u:H)-J (u:H)=(t:ℂ) • J (A u):=by
    calc
      _=(J (u:H)+(t:ℂ) • J (A u))-J (u:H):=congrArg (fun x:H=>x-J (u:H)) he.symm
      _=_:=by abel
  rw [hd,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_smul]

theorem spectator_yosida_positive (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(x:H):0≤(⟪x,spectatorYosida A hA hpos t ht x⟫_ℂ).re:=by
  obtain ⟨u,hu⟩:=spectator_shift_surjective A hA hpos ht x
  rw [←hu,spectator_shift_apply]
  have hj:=spectator_resolvent_graph A hA hpos ht u
  change 0≤(⟪(u:H)+(t:ℂ) • A u,(t:ℂ)⁻¹ • ((u:H)+(t:ℂ) • A u-
      spectatorResolvent A hA hpos t ht ((u:H)+(t:ℂ) • A u))⟫_ℂ).re
  rw [hj,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_smul,
    inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hnon:0≤(⟪A u,A u⟫_ℂ).re:=inner_self_nonneg (𝕜:=ℂ) (x:=A u)
  exact add_nonneg (hpos u) (mul_nonneg ht.le hnon)

theorem spectator_resolvent_domain_error (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(u:A.domain):
    ‖spectatorResolvent A hA hpos t ht (u:H)-(u:H)‖≤t*‖A u‖:=by
  let J:=spectatorResolvent A hA hpos t ht
  have he:=spectator_resolvent_graph A hA hpos ht u
  change J ((u:H)+(t:ℂ) • A u)=(u:H) at he
  rw [map_add,map_smul] at he
  change ‖J (u:H)-(u:H)‖≤_
  have hdiff:J (u:H)-(u:H)= -(t:ℂ) • J (A u):=by
    calc
      _=J (u:H)-(J (u:H)+(t:ℂ) • J (A u)):=congrArg (fun x:H=>J (u:H)-x) he.symm
      _=_:=by rw [neg_smul];abel
  rw [hdiff,norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (spectator_resolvent_contract A hA hpos ht (A u)) ht.le

set_option maxHeartbeats 1000000 in
theorem spectator_resolvent_strong (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    (t:ℕ→ℝ)(ht:∀ n,0<t n)(h0:Tendsto t atTop (𝓝 0))(x:H):
    Tendsto (fun n=>spectatorResolvent A hA hpos (t n) (ht n) x) atTop (𝓝 x):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hv⟩:=Metric.mem_closure_iff.mp (hA.dense_domain x) (ε/4) (by positivity)
  let u:A.domain:=⟨v,hv.1⟩
  have hu:‖x-(u:H)‖<ε/4:=by
    change ‖x-v‖<ε/4
    rw [←dist_eq_norm]
    exact hv.2
  have htA:Tendsto (fun n=>t n*‖A u‖) atTop (𝓝 0):=by simpa using h0.mul tendsto_const_nhds
  filter_upwards [htA.eventually (eventually_lt_nhds (show (0:ℝ)<ε/2 by positivity))] with n hsmall
  let J:=spectatorResolvent A hA hpos (t n) (ht n)
  rw [dist_eq_norm]
  change ‖J x-x‖<ε
  have he:J x-x=J (x-(u:H))+(J (u:H)-(u:H))+((u:H)-x):=by rw [map_sub];abel
  rw [he]
  calc
    _≤‖J (x-(u:H))‖+‖J (u:H)-(u:H)‖+‖(u:H)-x‖:=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _≤‖x-(u:H)‖+t n*‖A u‖+‖x-(u:H)‖:=by
      rw [norm_sub_rev (u:H) x]
      gcongr
      · exact spectator_resolvent_contract A hA hpos (ht n) _
      · exact spectator_resolvent_domain_error A hA hpos (ht n) u
    _<ε:=by linarith

end
end ScottFourier
#print axioms ScottFourier.spectator_resolvent_contract
#print axioms ScottFourier.spectator_yosida_graph
#print axioms ScottFourier.spectator_yosida_positive
#print axioms ScottFourier.spectator_resolvent_strong
