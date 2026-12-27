import LondonFormOperatorBridge
namespace LondonOperator
noncomputable section
open Set Filter
open scoped LinearPMap InnerProductSpace Topology
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

def spectralShift (A:H→ₗ.[ℂ]H)(r:ℝ):A.domain→ₗ[ℂ]H :=
  A.toFun-(r:ℂ) • A.domain.subtype
lemma spectralShift_apply (A:H→ₗ.[ℂ]H)(r:ℝ)(u:A.domain):
    spectralShift A r u=A u-(r:ℂ) • (u:H) := rfl

lemma selfadjoint_symmetric_inner (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)(u v:A.domain):
    ⟪A u,(v:H)⟫_ℂ=⟪(u:H),A v⟫_ℂ := by
  have hg:( (u:H), A u)∈A†.graph:=by
    rw [LinearPMap.isSelfAdjoint_def.mp hA]
    exact A.mem_graph u
  obtain ⟨w,hw,hW⟩:=A†.mem_graph_iff.mp hg
  have h:=LinearPMap.adjoint_isFormalAdjoint hA.dense_domain w v
  change ⟪A† w,(v:H)⟫_ℂ=⟪(w:H),A v⟫_ℂ at h
  rwa [hw,hW] at h

lemma spectralShift_symmetric (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)(r:ℝ)(u v:A.domain):
    ⟪spectralShift A r u,(v:H)⟫_ℂ=⟪(u:H),spectralShift A r v⟫_ℂ := by
  rw [spectralShift_apply,spectralShift_apply,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,selfadjoint_symmetric_inner A hA]

lemma spectralShift_q (A:H→ₗ.[ℂ]H)(r:ℝ)(u:A.domain):
    (⟪(u:H),spectralShift A r u⟫_ℂ).re=(⟪(u:H),A u⟫_ℂ).re-r*‖(u:H)‖^2 := by
  have h : (⟪(u:H),(u:H)⟫_ℂ).re=‖(u:H)‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) (u:H)).symm
  rw [spectralShift_apply,inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h]

lemma spectralShift_norm_lower (A:H→ₗ.[ℂ]H)(r:ℝ){d:ℝ}(hd:0<d)
    (hLo:∀u:A.domain,d*‖(u:H)‖^2≤(⟪(u:H),spectralShift A r u⟫_ℂ).re)(u:A.domain):
    d*‖(u:H)‖≤‖spectralShift A r u‖ := by
  have hCS:=re_inner_le_norm (𝕜:=ℂ) (u:H) (spectralShift A r u)
  change (⟪(u:H),spectralShift A r u⟫_ℂ).re≤_ at hCS
  by_contra! hn
  have hp:0<‖(u:H)‖:=by
    by_contra! h
    have h0:‖(u:H)‖=0:=le_antisymm h (norm_nonneg _)
    rw [h0,mul_zero] at hn
    exact (not_lt_of_ge (norm_nonneg _)) hn
  have H1:=mul_lt_mul_of_pos_right hn hp
  nlinarith only [hLo u,hCS,H1]

theorem spectralShift_closed_range (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)(r:ℝ){d:ℝ}(hd:0<d)
    (hLo:∀u:A.domain,d*‖(u:H)‖^2≤(⟪(u:H),spectralShift A r u⟫_ℂ).re):
    IsClosed (Set.range (spectralShift A r)) := by
  apply IsSeqClosed.isClosed
  intro f z hf hlim
  choose u hu using hf
  have huC:CauchySeq (fun n=>(u n:H)):=by
    have hC:=hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hC ⊢
    intro ε hε
    obtain ⟨N,hN⟩:=hC (d*ε) (mul_pos hd hε)
    refine ⟨N,fun m hm n hn=>?_⟩
    have h:=spectralShift_norm_lower A r hd hLo (u m-u n)
    rw [map_sub,hu m,hu n] at h
    specialize hN m hm n hn
    rw [dist_eq_norm] at hN ⊢
    exact lt_of_mul_lt_mul_left (h.trans_lt hN) hd.le
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete huC
  have hAeq (n:ℕ): A (u n)=f n+(r:ℂ) • (u n:H):=by
    exact sub_eq_iff_eq_add.mp (hu n)
  have ha:Tendsto (fun n=>A (u n)) atTop (𝓝 (z+(r:ℂ)•v)):=by
    simp_rw [hAeq]
    exact hlim.add (hv.const_smul (r:ℂ))
  have hg:(v,z+(r:ℂ)•v)∈A.graph:=
    hA.isClosed.mem_of_tendsto (hv.prodMk_nhds ha) (Eventually.of_forall (fun n=>A.mem_graph (u n)))
  obtain ⟨w,hw⟩:=A.mem_graph_iff.mp hg
  refine ⟨w,?_⟩
  rw [spectralShift_apply,hw.1,hw.2,add_sub_cancel_right]

theorem spectralShift_bijective (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)(r:ℝ){d:ℝ}(hd:0<d)
    (hLo:∀u:A.domain,d*‖(u:H)‖^2≤(⟪(u:H),spectralShift A r u⟫_ℂ).re):
    Function.Bijective (spectralShift A r) := by
  constructor
  · intro u v huv
    have h:=spectralShift_norm_lower A r hd hLo (u-v)
    rw [map_sub,huv,_root_.sub_self,norm_zero] at h
    have H:‖((u-v:A.domain):H)‖=0:=by
      have h' : d*‖((u-v:A.domain):H)‖≤d*0:=by simpa only [mul_zero] using h
      exact le_antisymm (le_of_mul_le_mul_left h' hd) (norm_nonneg _)
    apply Subtype.ext
    exact sub_eq_zero.mp (norm_eq_zero.mp H)
  · let K:=LinearMap.range (spectralShift A r)
    have hK:IsClosed (K:Set H):=spectralShift_closed_range A hA r hd hLo
    letI : CompleteSpace K := hK.completeSpace_coe
    have hOrth:Kᗮ=⊥:=by
      apply le_antisymm _ bot_le
      intro x hx
      have hx' (u:A.domain):⟪x,spectralShift A r u⟫_ℂ=0:=
        (K.mem_orthogonal' x).mp hx _ ⟨u,rfl⟩
      have he(u:A.domain):⟪(r:ℂ)•x,(u:H)⟫_ℂ=⟪x,A u⟫_ℂ:=by
        have H:=hx' u
        rw [spectralShift_apply,inner_sub_right,inner_smul_right,sub_eq_zero] at H
        rw [inner_smul_left,Complex.conj_ofReal] <;> exact H.symm
      let y:A†.domain:=⟨x,LinearPMap.mem_adjoint_domain_of_exists x ⟨(r:ℂ)•x,he⟩⟩
      have hy:A† y=(r:ℂ)•x:=LinearPMap.adjoint_apply_eq hA.dense_domain y he
      have hg:(x,(r:ℂ)•x)∈A†.graph:=A†.mem_graph_iff.mpr ⟨y,rfl,hy⟩
      rw [LinearPMap.isSelfAdjoint_def.mp hA] at hg
      obtain ⟨z,hz⟩:=A.mem_graph_iff.mp hg
      have hq:spectralShift A r z=0:=by rw [spectralShift_apply,hz.1,hz.2,_root_.sub_self]
      have h:=spectralShift_norm_lower A r hd hLo z
      rw [hq,norm_zero,hz.1] at h
      have H:‖x‖=0:=by
        have h' : d*‖x‖≤d*0:=by simpa only [mul_zero] using h
        exact le_antisymm (le_of_mul_le_mul_left h' hd) (norm_nonneg _)
      exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp H)
    have htop:K=⊤:=Submodule.orthogonal_eq_bot_iff.mp hOrth
    intro w
    have hw:w∈K:=htop ▸ Submodule.mem_top
    exact hw

/-- Real resolvent of an unbounded operator: its shift has an everywhere
defined bounded two-sided inverse. This characterizes the ordinary
real spectral points without assuming the operator is bounded. -/
def londonRealResolvent (A:H→ₗ.[ℂ]H)(r:ℝ):Prop :=
  ∃ B:H→L[ℂ]H,∀x y:H,(x,y+(r:ℂ)•x)∈A.graph↔B y=x

def londonRealSpectrum (A:H→ₗ.[ℂ]H):Set ℝ := {r | ¬londonRealResolvent A r}

theorem real_resolvent_below_form_lower (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)
    {m r:ℝ}(hr:r<m)(hLo:∀u:A.domain,m*‖(u:H)‖^2≤(⟪(u:H),A u⟫_ℂ).re):
    londonRealResolvent A r := by
  let d:=m-r
  have hd:0<d:=sub_pos.mpr hr
  have hS (u:A.domain):d*‖(u:H)‖^2≤(⟪(u:H),spectralShift A r u⟫_ℂ).re:=by
    rw [spectralShift_q]
    unfold d
    nlinarith only [hLo u]
  let e:A.domain≃ₗ[ℂ]H:=LinearEquiv.ofBijective (spectralShift A r) (spectralShift_bijective A hA r hd hS)
  let C:H→ₗ[ℂ]H:=A.domain.subtype.comp e.symm.toLinearMap
  have hC(y:H):‖C y‖≤d⁻¹*‖y‖:=by
    have h:=spectralShift_norm_lower A r hd hS (e.symm y)
    change d*‖C y‖≤‖e (e.symm y)‖ at h
    rw [e.apply_symm_apply] at h
    rw [←div_eq_inv_mul,le_div_iff₀ hd,mul_comm]
    exact h
  let B:=C.mkContinuous d⁻¹ hC
  refine ⟨B,fun x y=>?_⟩
  constructor
  · intro h
    obtain ⟨u,hu,hA⟩:=A.mem_graph_iff.mp h
    have h:e u=y:=by
      change spectralShift A r u=y
      rw [spectralShift_apply,hu,hA,add_sub_cancel_right]
    change (e.symm y:H)=x
    rw [←h,e.symm_apply_apply,hu]
  · intro h
    change (e.symm y:H)=x at h
    refine A.mem_graph_iff.mpr ⟨e.symm y,h,?_⟩
    have hE:e (e.symm y)=y:=e.apply_symm_apply y
    change spectralShift A r (e.symm y)=y at hE
    rw [spectralShift_apply,h,sub_eq_iff_eq_add] at hE
    exact hE

/-- For any self-adjoint operator, a sharp lower numerical-range bound
is an actual lowest real spectral point. The endpoint argument uses the
positivity of the shift and a putative bounded inverse; no assumption
of an eigenstate at the spectral bottom is made. -/
theorem real_spectral_bottom_of_sharp_lower (A:H→ₗ.[ℂ]H)(hA:IsSelfAdjoint A)
    (m:ℝ)(hLo:∀u:A.domain,m*‖(u:H)‖^2≤(⟪(u:H),A u⟫_ℂ).re)
    (hSharp:∀ε:ℝ,0<ε→∃u:A.domain,‖(u:H)‖=1∧(⟪(u:H),A u⟫_ℂ).re<m+ε):
    IsGLB (londonRealSpectrum A) m := by
  have hEnd:m∈londonRealSpectrum A:=by
    intro hR
    obtain ⟨R,hInv⟩:=hR
    let c:=‖R‖+1
    have hc:0<c:=by unfold c;positivity
    let t:ℝ:= -c⁻¹
    have ht:t<0:=neg_neg_of_pos (inv_pos.mpr hc)
    obtain ⟨u,hu,hNear⟩:=hSharp (-t/2) (by linarith)
    have hgu:(R (u:H),(u:H)+(m:ℂ)•R (u:H))∈A.graph:=
      (hInv _ _).2 rfl
    obtain ⟨v,hv,hAv⟩:=A.mem_graph_iff.mp hgu
    have hTv:spectralShift A m v=(u:H):=by
      rw [spectralShift_apply,hv,hAv,add_sub_cancel_right]
    have hV:‖(v:H)‖≤‖R‖:=by
      rw [hv];simpa only [hu,mul_one] using R.le_opNorm (u:H)
    let q:=fun w:A.domain=>(⟪(w:H),spectralShift A m w⟫_ℂ).re
    have hq (w:A.domain):0≤q w:=by
      unfold q;rw [spectralShift_q];linarith only [hLo w]
    have hqu:q u < -t/2:=by
      unfold q;rw [spectralShift_q,hu,one_pow,mul_one];linarith only [hNear]
    have hqv:q v≤‖R‖:=by
      unfold q;rw [hTv]
      have H:=re_inner_le_norm (𝕜:=ℂ) (v:H) (u:H)
      rw [hu,mul_one] at H
      exact H.trans hV
    have hcross:(⟪(u:H),spectralShift A m v⟫_ℂ).re=1:=by
      rw [hTv]
      change RCLike.re ⟪(u:H),(u:H)⟫_ℂ=1
      rw [←norm_sq_eq_re_inner (𝕜:=ℂ),hu,one_pow]
    have hcross':(⟪(v:H),spectralShift A m u⟫_ℂ).re=1:=by
      rw [←spectralShift_symmetric A hA m v u,←inner_conj_symm]
      rw [Complex.conj_re,hcross]
    have hExpand:q (u+(t:ℂ)•v)=q u+2*t+t^2*q v:=by
      unfold q
      simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,
        inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,hcross,hcross']
      ring
    have hT:t^2*c= -t:=by
      unfold t;field_simp [hc.ne'] <;> ring
    have hqv':q v≤c:=hqv.trans (by unfold c;linarith)
    have H:=mul_le_mul_of_nonneg_left hqv' (sq_nonneg t)
    rw [hT] at H
    have H0:=hq (u+(t:ℂ)•v)
    rw [hExpand] at H0
    linarith only [H,H0,hqu,ht]
  refine ⟨?_,?_⟩
  · intro r hr
    by_contra! h
    exact hr (real_resolvent_below_form_lower A hA h hLo)
  · intro r hr
    exact hr hEnd

#print axioms spectralShift_bijective
#print axioms real_resolvent_below_form_lower
#print axioms real_spectral_bottom_of_sharp_lower
end
end LondonOperator
