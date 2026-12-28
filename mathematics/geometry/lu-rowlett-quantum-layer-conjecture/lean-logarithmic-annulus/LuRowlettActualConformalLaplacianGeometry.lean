import LuRowlettActualConformalNormalRegularity
open Set Filter Metric Real MeasureTheory
open scoped Topology InnerProductSpace BigOperators Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem differentiatedConformalMetric {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B:ℂ→E) (DA DB:ℂ→L[ℝ]E) (z:ℂ)
    (hA:HasFDerivAt A DA z) (hB:HasFDerivAt B DB z)
    (hEq:(fun w=>⟪A w,A w⟫_ℝ)=ᶠ[𝓝 z](fun w=>⟪B w,B w⟫_ℝ))
    (hCross:(fun w=>⟪A w,B w⟫_ℝ)=ᶠ[𝓝 z](fun _=>0)):
    (∀ e,⟪A z,DA e⟫_ℝ=⟪B z,DB e⟫_ℝ) ∧
    (∀ e,⟪A z,DB e⟫_ℝ+⟪DA e,B z⟫_ℝ=0):=by
  have h1:=(hA.inner ℝ hA).unique ((hB.inner ℝ hB).congr_of_eventuallyEq hEq)
  have h2:=(hA.inner ℝ hB).unique ((hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq hCross)
  constructor
  · intro e
    have he:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L e) h1
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply] at he
    rw [real_inner_comm (A z) (DA e),real_inner_comm (B z) (DB e)] at he
    linarith
  · intro e
    have he:=congrArg (fun L:ℂ→L[ℝ]ℝ=>L e) h2
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,ContinuousLinearMap.zero_apply] using he

theorem dimensionThreeNormalComponent (A B N Z:Vector3)
    (hA:A≠0) (hB:B≠0) (hN:‖N‖=1)
    (hAB:⟪A,B⟫_ℝ=0) (hAN:⟪A,N⟫_ℝ=0) (hBN:⟪B,N⟫_ℝ=0)
    (hZA:⟪A,Z⟫_ℝ=0) (hZB:⟪B,Z⟫_ℝ=0) (c:ℝ) (hZN:⟪N,Z⟫_ℝ=c):
    Z=c • N:=by
  let F:Fin 3→Vector3:=![A,B,N]
  have hN0:N≠0:=by intro he;rw [he,norm_zero] at hN;norm_num at hN
  have hz:∀ i,F i≠0:=by intro i;fin_cases i <;> first | exact hA | exact hB | exact hN0
  have ho:Pairwise fun i j=>⟪F i,F j⟫_ℝ=0:=by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hAB | exact hAN | exact hBN |
      exact (real_inner_comm A B).trans hAB | exact (real_inner_comm A N).trans hAN | exact (real_inner_comm B N).trans hBN
  have hsp:(Submodule.span ℝ (range F))=⊤:=
    (linearIndependent_of_ne_zero_of_inner_eq_zero hz ho).span_eq_top_of_card_eq_finrank (by rw [finrank_euclideanSpace])
  have hOrth:Z-c • N∈(Submodule.span ℝ (range F))ᗮ:=by
    rw [Submodule.mem_orthogonal]
    intro u hu
    apply Submodule.span_induction (p:=fun u _=>⟪u,Z-c • N⟫_ℝ=0) _ _ _ _ hu
    · intro u hu
      obtain ⟨i,rfl⟩:=hu
      fin_cases i
      · change ⟪A,Z-c • N⟫_ℝ=0;rw [inner_sub_right,real_inner_smul_right,hZA,hAN,mul_zero,sub_zero]
      · change ⟪B,Z-c • N⟫_ℝ=0;rw [inner_sub_right,real_inner_smul_right,hZB,hBN,mul_zero,sub_zero]
      · change ⟪N,Z-c • N⟫_ℝ=0;rw [inner_sub_right,real_inner_smul_right,hZN,real_inner_self_eq_norm_sq,hN,one_pow,mul_one,sub_self]
    · simp
    · intro u v hu hv h1 h2;rw [inner_add_left,h1,h2,add_zero]
    · intro a u hu h1;rw [real_inner_smul_left,h1,mul_zero]
  rw [Submodule.mem_orthogonal,hsp] at hOrth
  have hh:=hOrth (Z-c • N) (Submodule.mem_top)
  rw [real_inner_self_eq_norm_sq] at hh
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Z-c • N)])

theorem conformalMeanCurvatureVectorAt (A B:ℂ→Vector3) (DA DB:ℂ→L[ℝ]Vector3) (z:ℂ)
    (hA:HasFDerivAt A DA z) (hB:HasFDerivAt B DB z)
    (hEq:(fun w=>⟪A w,A w⟫_ℝ)=ᶠ[𝓝 z](fun w=>⟪B w,B w⟫_ℝ))
    (hCross:(fun w=>⟪A w,B w⟫_ℝ)=ᶠ[𝓝 z](fun _=>0))
    (hMix:DA Complex.I=DB 1)
    (N:Vector3) (hA0:A z≠0) (hB0:B z≠0) (hN:‖N‖=1)
    (hAN:⟪A z,N⟫_ℝ=0) (hBN:⟪B z,N⟫_ℝ=0)
    (H v:ℝ) (hTrace:⟪N,DA 1+DB Complex.I⟫_ℝ=2*H*Real.exp (2*v)):
    DA 1+DB Complex.I=(2*H*Real.exp (2*v)) • N:=by
  obtain ⟨hDiag,hOff⟩:=differentiatedConformalMetric A B DA DB z hA hB hEq hCross
  have hAB:⟪A z,B z⟫_ℝ=0:=hCross.eq_of_nhds
  have hZA:⟪A z,DA 1+DB Complex.I⟫_ℝ=0:=by
    rw [inner_add_right,hDiag 1]
    have ho:=hOff Complex.I
    rw [hMix,real_inner_comm (B z) (DB 1)] at ho
    linarith
  have hZB:⟪B z,DA 1+DB Complex.I⟫_ℝ=0:=by
    rw [inner_add_right,←hDiag Complex.I,hMix]
    have ho:=hOff 1
    rw [real_inner_comm (B z) (DA 1)] at ho
    linarith
  exact dimensionThreeNormalComponent _ _ N _ hA0 hB0 hN hAB hAN hBN hZA hZB _ hTrace

#print axioms differentiatedConformalMetric
#print axioms dimensionThreeNormalComponent
#print axioms conformalMeanCurvatureVectorAt
end
end LuRowlettLogPotential
