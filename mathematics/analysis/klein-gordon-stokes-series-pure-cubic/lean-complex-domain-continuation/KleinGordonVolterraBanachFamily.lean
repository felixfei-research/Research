import KleinGordonTransverseResolvent
import KleinGordonHistoryBanachProduct

open scoped ENNReal NNReal
open MeasureTheory Set Filter intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

abbrev StepKernelSpace (a b : ℝ) := C(Icc a b × Icc a b,Wiener→L[ℂ] Wiener)

noncomputable def compactKernelExtend (a b : ℝ) (hab : a≤b) (K : StepKernelSpace a b) :
    C(Icc a b × ℝ,Wiener→L[ℂ] Wiener) :=
  ⟨fun x=>K (x.1,clampInterval a b hab x.2),
    K.continuous.comp (continuous_fst.prodMk ((clampInterval_continuous a b hab).comp continuous_snd))⟩

noncomputable def compactVolterra (a b : ℝ) (hab : a≤b) (K : StepKernelSpace a b) :
    RayFunctions a b→L[ℂ] RayFunctions a b :=
  volterraCLM hab (compactKernelExtend a b hab K) ‖K‖ (@norm_nonneg (StepKernelSpace a b) _ K) (fun _ _ _=>K.norm_coe_le_norm _)

theorem compactVolterra_apply (a b : ℝ) (hab : a≤b) (K : StepKernelSpace a b) (u : RayFunctions a b)
    (t : Icc a b) :
    compactVolterra a b hab K u t = ∫ s in a..(t:ℝ),K (t,clampInterval a b hab s) (u (clampInterval a b hab s)) := rfl

/-- Continuous linear map from a true continuous compact kernel to
its Bochner Volterra integral operator on the Banach space of continuous step
fields. The operator norm of this linear map is at most the step length. -/
noncomputable def compactVolterraCLM (a b : ℝ) (hab : a≤b) :
    StepKernelSpace a b→L[ℂ] RayFunctions a b→L[ℂ] RayFunctions a b := by
  let F : StepKernelSpace a b→ₗ[ℂ] (RayFunctions a b→L[ℂ] RayFunctions a b) :=
    {toFun:=compactVolterra a b hab
     map_add':=fun K L=>by
       apply ContinuousLinearMap.ext
       intro u
       apply ContinuousMap.ext
       intro t
       simp only [compactVolterra_apply,ContinuousLinearMap.add_apply,ContinuousMap.add_apply]
       change (∫ s in a..(t:ℝ),K (t,clampInterval a b hab s) (u (clampInterval a b hab s))+
         L (t,clampInterval a b hab s) (u (clampInterval a b hab s)))=_
       rw [intervalIntegral.integral_add]
       · exact (volterraIntegrand_continuous hab (compactKernelExtend a b hab K) u t).intervalIntegrable _ _
       · exact (volterraIntegrand_continuous hab (compactKernelExtend a b hab L) u t).intervalIntegrable _ _
     map_smul':=fun (z:ℂ) K=>by
       apply ContinuousLinearMap.ext
       intro u
       apply ContinuousMap.ext
       intro t
       simp only [compactVolterra_apply,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply]
       change (∫ s in a..(t:ℝ),z • K (t,clampInterval a b hab s) (u (clampInterval a b hab s)))=_
       rw [intervalIntegral.integral_smul]
       rfl}
  exact LinearMap.mkContinuous (𝕜:=ℂ) (𝕜₂:=ℂ) (E:=StepKernelSpace a b) (F:=RayFunctions a b→L[ℂ] RayFunctions a b) (σ:=RingHom.id ℂ) F (b-a) (fun K=>by
    change ‖compactVolterra a b hab K‖≤(b-a)*‖K‖
    exact volterraCLM_opNorm hab (compactKernelExtend a b hab K) ‖K‖ (@norm_nonneg (StepKernelSpace a b) _ K)
      (fun _ _ _=>K.norm_coe_le_norm _))

theorem compactVolterraCLM_apply (a b : ℝ) (hab : a≤b) (K : StepKernelSpace a b) :
    compactVolterraCLM a b hab K=compactVolterra a b hab K := rfl

noncomputable def historyKernelProduct (a b T : ℝ) (hT : 0≤T)
    (K : HistorySpace T) (R : RayOperatorFamily a b) : StepKernelSpace a b :=
  ⟨fun x=>(wienerConvolutionCLM (K (clampInterval 0 T hT ((x.1:ℝ)-(x.2:ℝ))))).comp (R x.2),by
    apply Continuous.clm_comp
    · exact wienerConvolutionCLM.continuous.comp (K.continuous.comp ((clampInterval_continuous 0 T hT).comp ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd))))
    · exact R.continuous.comp continuous_snd⟩

theorem historyKernelProduct_apply (a b T : ℝ) (hT : 0≤T)
    (K : HistorySpace T) (R : RayOperatorFamily a b) (x : Icc a b × Icc a b) (v : Wiener) :
    historyKernelProduct a b T hT K R x v =
    wienerConvolution (K (clampInterval 0 T hT ((x.1:ℝ)-(x.2:ℝ)))) (R x.2 v) := rfl

theorem historyKernelProduct_bound (a b T : ℝ) (hT : 0≤T)
    (K : HistorySpace T) (R : RayOperatorFamily a b) :
    ‖historyKernelProduct a b T hT K R‖≤‖K‖*‖R‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖(wienerConvolutionCLM (K (clampInterval 0 T hT ((x.1:ℝ)-(x.2:ℝ))))).comp (R x.2)‖≤_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((wienerConvolutionCLM_opNorm _).trans (K.norm_coe_le_norm _)) (R.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

/-- The actual Wiener convolution-resolvent kernel depends continuously
bilinearly on the complete history kernel and the complete resolvent family. -/
noncomputable def historyKernelProductCLM (a b T : ℝ) (hT : 0≤T) :
    HistorySpace T→L[ℂ] RayOperatorFamily a b→L[ℂ] StepKernelSpace a b := by
  let P : HistorySpace T→ₗ[ℂ] RayOperatorFamily a b→ₗ[ℂ] StepKernelSpace a b :=
    {toFun:=fun K=>{
      toFun:=historyKernelProduct a b T hT K
      map_add':=fun R S=>by
        apply ContinuousMap.ext
        intro t
        apply ContinuousLinearMap.ext
        intro v
        simp only [historyKernelProduct_apply,ContinuousMap.add_apply,ContinuousLinearMap.add_apply,wienerConvolution_add_right]
      map_smul':=fun (z:ℂ) R=>by
        apply ContinuousMap.ext
        intro t
        apply ContinuousLinearMap.ext
        intro v
        simp only [historyKernelProduct_apply,ContinuousMap.smul_apply,ContinuousLinearMap.smul_apply,wienerConvolution_smul_right]
        rfl}
     map_add':=fun K L=>by
       apply LinearMap.ext
       intro R
       apply ContinuousMap.ext
       intro t
       apply ContinuousLinearMap.ext
       intro v
       change wienerConvolution ((K+L) (clampInterval 0 T hT ((t.1:ℝ)-(t.2:ℝ)))) (R t.2 v)=_
       simp only [ContinuousMap.add_apply,LinearMap.add_apply,ContinuousLinearMap.add_apply,wienerConvolution_add_left]
       rfl
     map_smul':=fun (z:ℂ) K=>by
       apply LinearMap.ext
       intro R
       apply ContinuousMap.ext
       intro t
       apply ContinuousLinearMap.ext
       intro v
       change wienerConvolution ((z • K) (clampInterval 0 T hT ((t.1:ℝ)-(t.2:ℝ)))) (R t.2 v)=_
       simp only [ContinuousMap.smul_apply,LinearMap.smul_apply,ContinuousLinearMap.smul_apply,wienerConvolution_smul_left]
       rfl}
  exact LinearMap.mkContinuous₂ (𝕜:=ℂ) (𝕜₂:=ℂ) (𝕜₃:=ℂ) (E:=HistorySpace T) (F:=RayOperatorFamily a b) (G:=StepKernelSpace a b) (σ₂₃:=RingHom.id ℂ) (σ₁₃:=RingHom.id ℂ) P 1 (fun K R=>by
    change ‖historyKernelProduct a b T hT K R‖≤1*‖K‖*‖R‖
    simpa only [one_mul] using historyKernelProduct_bound a b T hT K R)

theorem historyKernelProductCLM_apply (a b T : ℝ) (hT : 0≤T) (K : HistorySpace T) (R : RayOperatorFamily a b) :
    historyKernelProductCLM a b T hT K R=historyKernelProduct a b T hT K R := rfl

end KGActual
#print axioms KGActual.compactVolterraCLM_apply
#print axioms KGActual.historyKernelProductCLM_apply
