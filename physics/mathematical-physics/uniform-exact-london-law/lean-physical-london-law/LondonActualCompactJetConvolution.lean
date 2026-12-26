import LondonActualManyNeutralFiniteReadout
import Mathlib.Topology.ContinuousMap.Compact
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

abbrev LondonC1JetValue (X:Type*)[NormedAddCommGroup X][NormedSpace ℝ X]:=ℝ×(X→L[ℝ]ℝ)

local instance londonJetNAG (K:Set X)[CompactSpace K]:NormedAddCommGroup (BoundedContinuousFunction K (LondonC1JetValue X)):=inferInstance
local instance londonJetNS (K:Set X)[CompactSpace K]:NormedSpace ℝ (BoundedContinuousFunction K (LondonC1JetValue X)):=inferInstance

def londonCompactJet (K:Set X)[CompactSpace K](f:X→ℝ)(hf:ContDiff ℝ 1 f):BoundedContinuousFunction K (LondonC1JetValue X):=
  BoundedContinuousFunction.mkOfCompact
    (⟨fun x:K=>(f x,fderiv ℝ f x), (hf.continuous.prodMk (hf.continuous_fderiv le_rfl)).comp continuous_subtype_val⟩ : C(K,LondonC1JetValue X))

lemma london_translated_contDiff (φ:X→ℝ)(hφ:ContDiff ℝ 1 φ)(y:X):
    ContDiff ℝ 1 (fun x=>φ (x-y)):=hφ.comp (contDiff_id.sub contDiff_const)

lemma london_translated_fderiv (φ:X→ℝ)(hφ:ContDiff ℝ 1 φ)(x y:X):
    fderiv ℝ (fun z=>φ (z-y)) x=fderiv ℝ φ (x-y):=by
  have h:=((hφ.differentiable le_rfl (x-y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const y x)))
  simpa using h.fderiv

/-- Actual compact C¹ jets of translates vary continuously with the
translation parameter, in the uniform value-plus-derivative norm. -/
lemma london_compact_jet_translated_continuous (K:Set X)[CompactSpace K](φ:X→ℝ)(hφ:ContDiff ℝ 1 φ):
    Continuous (fun y:X=>londonCompactJet K (fun x=>φ (x-y)) (london_translated_contDiff φ hφ y)):=by
  let J:=fun y:X=>(⟨fun x:K=>(φ ((x:X)-y),fderiv ℝ (fun z=>φ (z-y)) x),
     ((london_translated_contDiff φ hφ y).continuous.prodMk
       ((london_translated_contDiff φ hφ y).continuous_fderiv le_rfl)).comp continuous_subtype_val⟩ :C(K,LondonC1JetValue X))
  have hJ:Continuous J:=by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have H:Function.uncurry (fun y:X=>fun x:K=>J y x)=fun p:X×K=>(φ ((p.2:X)-p.1),fderiv ℝ φ ((p.2:X)-p.1)):=by
      funext p
      unfold Function.uncurry J
      simp [london_translated_fderiv φ hφ]
    rw [H]
    exact (hφ.continuous.prodMk (hφ.continuous_fderiv le_rfl)).comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)
  exact (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact K (LondonC1JetValue X)).isUniformInducing.uniformContinuous.continuous.comp hJ

/-- Integration of a continuous compactly supported function valued in
a closed linear subspace stays in that subspace.  This is the actual
Bochner integral, by embedding the complete closed subspace. -/
lemma london_integral_closed_submodule {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][CompleteSpace V]
    (P:Submodule ℝ V)(hP:IsClosed (P:Set V))(F:X→V)(hF:Continuous F)(hS:HasCompactSupport F)(hMem:∀x,F x∈P):
    (∫x,F x ∂ν)∈P:=by
  letI:CompleteSpace P:=hP.completeSpace_coe
  let G:X→P:=fun x=>⟨F x,hMem x⟩
  have hG:Continuous G:=hF.subtype_mk hMem
  have hGS:HasCompactSupport G:=by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro x hx
    apply subset_tsupport
    intro h
    apply hx
    exact Subtype.ext h
  let L:P→L[ℝ]V:=P.subtypeL
  have hInt:Integrable G ν:=hG.integrable_of_hasCompactSupport hGS
  have hEq:(∫x,F x ∂ν)=L (∫x,G x ∂ν):=L.integral_comp_comm hInt
  rw [hEq]
  exact (∫x,G x ∂ν).2

/-- The actual convolution's compact C¹ jet belongs to the closed linear
span of actual translated kernel jets, using only the shifts where the
input is nonzero.  In particular there is no assumed separability of
the original wavefunction. -/
theorem actual_london_compact_jet_convolution_span (K:Set X)[CompactSpace K]
    (f φ:X→ℝ)(hf:ContDiff ℝ 1 f)(hφ:ContDiff ℝ 1 φ)(hF:HasCompactSupport f)(hΦ:HasCompactSupport φ):
    let g:=f ⋆[ContinuousLinearMap.mul ℝ ℝ,ν] φ
    let hg:ContDiff ℝ 1 g:=hΦ.contDiff_convolution_right _ (hf.continuous.integrable_of_hasCompactSupport hF : Integrable f ν).locallyIntegrable hφ
    londonCompactJet K g hg ∈
      (Submodule.span ℝ {j:(BoundedContinuousFunction K (LondonC1JetValue X))|∃y:X,f y≠0 ∧ j=londonCompactJet K (fun x=>φ (x-y)) (london_translated_contDiff φ hφ y)}).topologicalClosure:=by
  intro g hg
  let T:=Submodule.span ℝ {j:(BoundedContinuousFunction K (LondonC1JetValue X))|∃y:X,f y≠0 ∧ j=londonCompactJet K (fun x=>φ (x-y)) (london_translated_contDiff φ hφ y)}
  let P:=T.topologicalClosure
  let J:=fun y:X=>londonCompactJet K (fun x=>φ (x-y)) (london_translated_contDiff φ hφ y)
  let F:=fun y:X=>f y•J y
  have hJC:Continuous J:=london_compact_jet_translated_continuous K φ hφ
  have hFC:Continuous F:=hf.continuous.smul hJC
  have hFS:HasCompactSupport F:=by
    apply HasCompactSupport.of_support_subset_isCompact hF
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by unfold F;rw [h,zero_smul])
  have hMem(y:X):F y∈P:=by
    by_cases h:f y=0
    · unfold F;rw [h,zero_smul];exact P.zero_mem
    · exact P.smul_mem _ (T.le_topologicalClosure (Submodule.subset_span ⟨y,h,rfl⟩))
  have hI:=london_integral_closed_submodule ν P T.isClosed_topologicalClosure F hFC hFS hMem
  have hFI:Integrable F ν:=hFC.integrable_of_hasCompactSupport hFS
  have hfI:LocallyIntegrable f ν:=(hf.continuous.integrable_of_hasCompactSupport hF : Integrable f ν).locallyIntegrable
  have hEq:londonCompactJet K g hg=(∫y:X,F y ∂ν):=by
    apply BoundedContinuousFunction.ext
    intro x
    have hEval:((∫y:X,F y ∂ν):(BoundedContinuousFunction K (LondonC1JetValue X))) x=∫y:X,(F y) x ∂ν:=
      ((BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm hFI).symm
    rw [hEval]
    change (g x,fderiv ℝ g x)=_
    have hD:fderiv ℝ g (x:X)=(f ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR X,ν] fderiv ℝ φ) x:=
      (hΦ.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hfI hφ (x:X)).fderiv
    rw [hD]
    have hPair:∀y:X,F y x=(f y*φ ((x:X)-y), f y• fderiv ℝ φ ((x:X)-y)):=by
      intro y
      simp [F,J,londonCompactJet,london_translated_fderiv φ hφ,smul_eq_mul]
    have hEq1: (fun y:X=>F y x)=(fun y=>(f y*φ ((x:X)-y),f y•fderiv ℝ φ ((x:X)-y))):=funext hPair
    rw [hEq1]
    have hInt:Integrable (fun y:X=>(f y*φ ((x:X)-y),f y•fderiv ℝ φ ((x:X)-y))) ν:=hEq1 ▸ (BoundedContinuousFunction.evalCLM ℝ x).integrable_comp hFI
    apply Prod.ext
    · change g x=(ContinuousLinearMap.fst ℝ ℝ (X→L[ℝ]ℝ)) (∫y:X,(f y*φ ((x:X)-y),f y•fderiv ℝ φ ((x:X)-y)) ∂ν)
      rw [←(ContinuousLinearMap.fst ℝ ℝ (X→L[ℝ]ℝ)).integral_comp_comm hInt]
      rfl
    · change (f ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR X,ν] fderiv ℝ φ) x=
        (ContinuousLinearMap.snd ℝ ℝ (X→L[ℝ]ℝ)) (∫y:X,(f y*φ ((x:X)-y),f y•fderiv ℝ φ ((x:X)-y)) ∂ν)
      rw [←(ContinuousLinearMap.snd ℝ ℝ (X→L[ℝ]ℝ)).integral_comp_comm hInt]
      rfl
  rw [hEq]
  exact hI

#print axioms actual_london_compact_jet_convolution_span
end
end LondonLower
