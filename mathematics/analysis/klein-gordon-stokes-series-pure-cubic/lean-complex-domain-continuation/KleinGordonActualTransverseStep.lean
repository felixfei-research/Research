import KleinGordonVolterraBanachFamily
import KleinGordonActualHistoryAnalyticSource
import KleinGordonAnalyticVolterraInverse

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

noncomputable def historyRestriction (a b T : ℝ) (ha : 0≤a) (hb : b≤T) :
    HistorySpace T→L[ℂ] RayFunctions a b := by
  let F : HistorySpace T→ₗ[ℂ] RayFunctions a b :=
    {toFun:=fun u=>⟨fun t=>u ⟨t,ha.trans t.2.1,t.2.2.trans hb⟩,u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
     map_add':=fun u v=>by ext t;rfl
     map_smul':=fun z u=>by ext t;rfl}
  exact LinearMap.mkContinuous (𝕜:=ℂ) (𝕜₂:=ℂ) (E:=HistorySpace T) (F:=RayFunctions a b) (σ:=RingHom.id ℂ) F 1 (fun u=>by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg u)).2
    intro t
    exact u.norm_coe_le_norm ⟨t,ha.trans t.2.1,t.2.2.trans hb⟩)

theorem historyRestriction_apply (a b T : ℝ) (ha : 0≤a) (hb : b≤T)
    (u : HistorySpace T) (t : Icc a b) : historyRestriction a b T ha hb u t=u ⟨t,ha.trans t.2.1,t.2.2.trans hb⟩ := rfl

/-- The actual short-step solution for the complete nonlinear history forcing
depends holomorphically on the nonreal direction p whenever the preceding
history does, as a continuous function on the entire step. The bound at the
base parameter is the actual old-data kernel bound and resolvent criterion. -/
theorem actual_transverse_history_step (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (c : ℕ→ℂ) (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1))
    (u : ℂ→HistorySpace a) (p0 : ℂ) (hp0 : p0.im≠0) (hu : AnalyticAt ℂ u p0)
    (C : ℝ) (hC : 0≤C)
    (hK : ∀ w∈Icc 0 (b-a),‖rayDerivativeKernel c (segmentCutoff a ha.le (u p0)) w‖≤C*w)
    (hsmall : C*(b-a)^2*rayBound p0 a<1) :
    ∃ G : ℂ→RayFunctions a b, AnalyticAt ℂ G p0 ∧
      ∀ᶠ p in nhds p0, ∃ hp : p.im≠0, ∀ t : Icc a b,
      G p t=rayNonlinear c (segmentCutoff a ha.le (u p)) t+
        ∫ s in a..(t:ℝ),wienerConvolution (rayDerivativeKernel c (segmentCutoff a ha.le (u p)) ((t:ℝ)-s))
          (rayInverseCLM p (clampInterval a b hab s) a ha (clampInterval a b hab s).2.1 hp
          (G p (clampInterval a b hab s))) := by
  have hb : 0≤b := ha.le.trans hab
  let K : ℂ→HistorySpace b := fun p=>actualHistoryKernel a b ha.le hb c (u p)
  let R : ℂ→RayOperatorFamily a b := rayResolventFamily a b ha hab
  let B : ℂ→RayFunctions a b := fun p=>historyRestriction a b b ha.le le_rfl (actualHistorySource a b ha.le hb c (u p))
  let A : ℂ→RayFunctions a b→L[ℂ] RayFunctions a b := fun p=>
    compactVolterraCLM a b hab (historyKernelProductCLM a b b hb (K p) (R p))
  have hKa : AnalyticAt ℂ K p0 :=
    AnalyticAt.comp (f:=u) (actualHistoryKernel_entire a b ha.le hb c L hL hc (u p0)) hu
  have hRa : AnalyticAt ℂ R p0 := actual_rayResolventFamily_analyticAt a b ha hab p0 hp0
  have hBa : AnalyticAt ℂ B p0 := by
    apply AnalyticAt.comp (f:=fun p=>actualHistorySource a b ha.le hb c (u p))
      ((historyRestriction a b b ha.le le_rfl).analyticAt _)
    exact AnalyticAt.comp (f:=u) (actualHistorySource_entire a b ha.le hb c L hL hc (u p0)) hu
  have hAa : AnalyticAt ℂ A p0 := by
    let P : HistorySpace b→L[ℂ] RayOperatorFamily a b→L[ℂ] StepKernelSpace a b := historyKernelProductCLM a b b hb
    have hPair : AnalyticAt ℂ (fun x : HistorySpace b × RayOperatorFamily a b=>P x.1 x.2) (K p0,R p0) :=
      ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℂ) (E:=HistorySpace b) (F:=RayOperatorFamily a b) (G:=StepKernelSpace a b) P (K p0,R p0)
    have hP : AnalyticAt ℂ (fun p=>historyKernelProductCLM a b b hb (K p) (R p)) p0 :=
      AnalyticAt.comp (g:=fun x : HistorySpace b × RayOperatorFamily a b=>P x.1 x.2) (f:=fun p=>(K p,R p)) (x:=p0) hPair (hKa.prod hRa)
    exact AnalyticAt.comp (f:=fun p=>historyKernelProductCLM a b b hb (K p) (R p)) (x:=p0)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=StepKernelSpace a b) (F:=RayFunctions a b→L[ℂ] RayFunctions a b)
        (compactVolterraCLM a b hab) _) hP
  have hlen : 0≤b-a := sub_nonneg.mpr hab
  have hR0 : 0≤rayBound p0 a := by unfold rayBound;positivity
  let J := historyKernelProductCLM a b b hb (K p0) (R p0)
  have hJ : ‖J‖≤C*(b-a)*rayBound p0 a := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    change ‖historyKernelProductCLM a b b hb (K p0) (R p0) x‖≤_
    rw [historyKernelProductCLM_apply]
    change ‖(wienerConvolutionCLM (K p0 (clampInterval 0 b hb ((x.1:ℝ)-(x.2:ℝ))))).comp (R p0 x.2)‖≤_
    have hw : (clampInterval 0 b hb ((x.1:ℝ)-(x.2:ℝ)):ℝ)∈Icc 0 (b-a) := by
      change max 0 (min b ((x.1:ℝ)-(x.2:ℝ)))∈Icc 0 (b-a)
      refine ⟨le_max_left _ _,max_le (sub_nonneg.mpr hab) ?_⟩
      exact (min_le_right _ _).trans (by linarith [x.1.2.2,x.2.2.1])
    have hk : ‖K p0 (clampInterval 0 b hb ((x.1:ℝ)-(x.2:ℝ)))‖≤C*(b-a) := by
      change ‖actualHistoryKernel a b ha.le hb c (u p0) (clampInterval 0 b hb ((x.1:ℝ)-(x.2:ℝ)))‖≤_
      rw [actualHistoryKernel_matches a b ha.le hb c L hL hc]
      exact (hK _ hw).trans (mul_le_mul_of_nonneg_left hw.2 hC)
    have hRbound : ‖R p0 x.2‖≤rayBound p0 a := by
      change ‖rayResolventFamily a b ha hab p0 x.2‖≤_
      rw [rayResolventFamily_apply a b ha hab p0 hp0 x.2]
      exact rayInverseCLM_opNorm p0 x.2 a ha x.2.2.1 hp0
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((wienerConvolutionCLM_opNorm _).trans hk) hRbound (norm_nonneg _) (mul_nonneg hC hlen))
  have hAnorm : ‖A p0‖<1 := by
    change ‖compactVolterraCLM a b hab J‖<1
    rw [compactVolterraCLM_apply]
    have hbound := volterraCLM_opNorm hab (compactKernelExtend a b hab J) ‖J‖ (@norm_nonneg (StepKernelSpace a b) _ J) (fun _ _ _=>J.norm_coe_le_norm _)
    refine hbound.trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hab)).trans_lt ?_
    convert hsmall using 1
    ring
  obtain ⟨G,hGa,hG⟩ := analytic_volterra_inverse A B p0 hAa hBa hAnorm
  refine ⟨G,hGa,?_⟩
  have hnr : ∀ᶠ p in nhds p0,p.im≠0 :=
    Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp0)
  filter_upwards [hG,hnr] with p hpG hp
  refine ⟨hp,?_⟩
  intro t
  have he := congrArg (fun v : RayFunctions a b=>v t) hpG
  change G p t=B p t+A p (G p) t at he
  rw [he]
  have hBt : B p t=rayNonlinear c (segmentCutoff a ha.le (u p)) t := by
    change historyRestriction a b b ha.le le_rfl (actualHistorySource a b ha.le hb c (u p)) t=_
    rw [historyRestriction_apply,actualHistorySource_matches a b ha.le hb c L hL hc]
  rw [hBt]
  congr 1
  change compactVolterraCLM a b hab (historyKernelProductCLM a b b hb (K p) (R p)) (G p) t=_
  rw [compactVolterraCLM_apply,compactVolterra_apply,historyKernelProductCLM_apply]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le t.2.1] at hs
  have hsb : s∈Icc a b := ⟨hs.1,hs.2.trans t.2.2⟩
  have hlag : (t:ℝ)-s∈Icc 0 b := ⟨by linarith [hs.2],by linarith [ha.le,hs.1,t.2.2]⟩
  dsimp only
  rw [historyKernelProduct_apply,clampInterval_of_mem a b hab s hsb]
  change wienerConvolution (K p (clampInterval 0 b hb ((t:ℝ)-s))) (R p ⟨s,hsb⟩ (G p ⟨s,hsb⟩))=_
  rw [clampInterval_of_mem 0 b hb ((t:ℝ)-s) hlag]
  have hk : K p ⟨(t:ℝ)-s,hlag⟩=rayDerivativeKernel c (segmentCutoff a ha.le (u p)) ((t:ℝ)-s) :=
    actualHistoryKernel_matches a b ha.le hb c L hL hc (u p) _
  rw [hk]
  change wienerConvolution _ (rayResolventFamily a b ha hab p ⟨s,hsb⟩ (G p ⟨s,hsb⟩))=_
  rw [rayResolventFamily_apply a b ha hab p hp ⟨s,hsb⟩]

end KGActual
#print axioms KGActual.actual_transverse_history_step
