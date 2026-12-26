import ScottPositiveSpectatorPair
import Mathlib.Analysis.InnerProductSpace.LinearPMap

namespace ScottFourier
noncomputable section
open scoped ComplexConjugate InnerProductSpace Topology
open Filter Set
open scoped LinearPMap

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectatorShift (A:H→ₗ.[ℂ] H) (t:ℝ):A.domain→ₗ[ℂ] H :=
  A.domain.subtype + (t:ℂ) • A.toFun

lemma spectator_shift_apply (A:H→ₗ.[ℂ] H) (t:ℝ) (u:A.domain):
    spectatorShift A t u = (u:H)+(t:ℂ) • A u := rfl

theorem spectator_shift_lower (A:H→ₗ.[ℂ] H)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t)(u:A.domain):‖(u:H)‖≤‖spectatorShift A t u‖:=by
  have h:=re_inner_le_norm (𝕜:=ℂ) (u:H) (spectatorShift A t u)
  change (⟪(u:H),spectatorShift A t u⟫_ℂ).re ≤ _ at h
  rw [spectator_shift_apply,inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have hs:(⟪(u:H),(u:H)⟫_ℂ).re=‖(u:H)‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) (u:H)).symm
  rw [hs] at h
  rw [spectator_shift_apply] at ⊢
  have hp:=mul_nonneg ht.le (hpos u)
  by_contra! hn
  nlinarith [norm_nonneg (u:H),norm_nonneg ((u:H)+(t:ℂ) • A u),
    mul_pos (sub_pos.mpr hn) (show 0<‖(u:H)‖ by linarith [norm_nonneg ((u:H)+(t:ℂ) • A u)])]

lemma spectator_shift_injective (A:H→ₗ.[ℂ] H)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t):Function.Injective (spectatorShift A t):=by
  intro u v huv
  have h:=spectator_shift_lower A hpos ht (u-v)
  rw [map_sub,huv,sub_self,norm_zero] at h
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

set_option maxHeartbeats 1000000 in
theorem spectator_shift_range_closed (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t):IsClosed (Set.range (spectatorShift A t)):=by
  apply IsSeqClosed.isClosed
  intro f z hf hlim
  choose u hu using hf
  have huC:CauchySeq (fun n=>(u n:H)):=by
    have hC:=hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hC ⊢
    intro ε hε
    obtain ⟨N,hN⟩:=hC ε hε
    refine ⟨N,fun m hm n hn=>?_⟩
    have h:=spectator_shift_lower A hpos ht (u m-u n)
    rw [map_sub,hu m,hu n] at h
    have hf:=hN m hm n hn
    rw [dist_eq_norm] at hf ⊢
    exact h.trans_lt hf
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete huC
  have hAeq (n:ℕ): A (u n)= (t:ℂ)⁻¹ • (f n-(u n:H)):=by
    have he:=hu n
    rw [spectator_shift_apply] at he
    rw [←he,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_smul]
  have ha:Tendsto (fun n=>A (u n)) atTop (𝓝 ((t:ℂ)⁻¹ • (z-v))):=by
    simp only [hAeq]
    exact (hlim.sub hv).const_smul (t:ℂ)⁻¹
  have hGraph:=hA.isClosed
  have hg : (v,(t:ℂ)⁻¹ • (z-v))∈A.graph :=
    hGraph.mem_of_tendsto (hv.prodMk_nhds ha) (Eventually.of_forall (fun n=>A.mem_graph (u n)))
  obtain ⟨w,hw⟩:=A.mem_graph_iff.mp hg
  refine ⟨w,?_⟩
  rw [spectator_shift_apply,hw.1,hw.2,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_smul,add_sub_cancel]
  
set_option maxHeartbeats 1000000 in
theorem spectator_shift_surjective (A:H→ₗ.[ℂ] H)(hA:IsSelfAdjoint A)
    (hpos:∀ u:A.domain,0≤(⟪(u:H),A u⟫_ℂ).re)
    {t:ℝ}(ht:0<t):Function.Surjective (spectatorShift A t):=by
  let K:=LinearMap.range (spectatorShift A t)
  have hK:IsClosed (K:Set H):=spectator_shift_range_closed A hA hpos ht
  letI : CompleteSpace K := hK.completeSpace_coe
  have hOrth:Kᗮ=⊥:=by
    apply le_antisymm _ bot_le
    intro x hx
    have hx' (u:A.domain):⟪x,spectatorShift A t u⟫_ℂ=0:=
      (K.mem_orthogonal' x).mp hx _ ⟨u,rfl⟩
    have he (u:A.domain):⟪(-(t:ℂ)⁻¹) • x,(u:H)⟫_ℂ=⟪x,A u⟫_ℂ:=by
      have he:=hx' u
      rw [spectator_shift_apply,inner_add_right,inner_smul_right] at he
      rw [inner_smul_left,map_neg,map_inv₀,Complex.conj_ofReal]
      have ht0:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ht.ne'
      field_simp [ht0]
      linear_combination -he
    let y:A.adjoint.domain:=⟨x,LinearPMap.mem_adjoint_domain_of_exists x ⟨(-(t:ℂ)⁻¹) • x,he⟩⟩
    have hy:A.adjoint y=(-(t:ℂ)⁻¹) • x:=LinearPMap.adjoint_apply_eq hA.dense_domain y he
    have hAdj:A.adjoint=A:=LinearPMap.isSelfAdjoint_def.mp hA
    have hxA:x∈A.domain:=hAdj ▸ y.prop
    let z:A.domain:=⟨x,hxA⟩
    have hz:A z=(-(t:ℂ)⁻¹) • x:=by
      have hg:(x, (-(t:ℂ)⁻¹) • x) ∈ A.adjoint.graph:=by
        rw [←hy];exact A.adjoint.mem_graph y
      rw [hAdj] at hg
      obtain ⟨v,hv⟩:=A.mem_graph_iff.mp hg
      have hzv:z=v:=Subtype.ext hv.1.symm
      rw [hzv,hv.2]
    have hreal: (⟪x,(-(t:ℂ)⁻¹) • x⟫_ℂ).re= -t⁻¹*‖x‖^2:=by
      rw [inner_smul_right,←Complex.ofReal_inv,←Complex.ofReal_neg,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact congrArg (fun r:ℝ=> -t⁻¹*r) (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
    have hpp:=hpos z
    change 0≤(⟪x,A z⟫_ℂ).re at hpp
    rw [hz,hreal] at hpp
    have hnon:‖x‖=0:=by
      by_contra hn
      have hn':0<‖x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      have hneg:=mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr ht)) (sq_pos_of_pos hn')
      linarith
    simpa [Submodule.mem_bot] using norm_eq_zero.mp hnon
  have htop:K=⊤:=Submodule.orthogonal_eq_bot_iff.mp hOrth
  intro z
  have hz:z∈K:=htop ▸ Submodule.mem_top
  exact hz

end
end ScottFourier
#print axioms ScottFourier.spectator_shift_lower
#print axioms ScottFourier.spectator_shift_surjective
