import KleinGordonRayStateFromVolterra
import KleinGordonVolterraBanachFamily

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

noncomputable def applyRayFamily (a b : ℝ) (R : RayOperatorFamily a b) (v : RayFunctions a b) : RayFunctions a b :=
  ⟨fun t=>R t (v t),R.continuous.clm_apply v.continuous⟩

theorem applyRayFamily_bound (a b : ℝ) (R : RayOperatorFamily a b) (v : RayFunctions a b) :
    ‖applyRayFamily a b R v‖≤‖R‖*‖v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (@norm_nonneg (RayOperatorFamily a b) _ R) (norm_nonneg _))).2
  intro t
  change ‖R t (v t)‖≤_
  exact ((R t).le_opNorm (v t)).trans (mul_le_mul (R.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg _) (@norm_nonneg (RayOperatorFamily a b) _ R))

/-- Actual ray inverse times the new source, as a continuous bilinear map
of the compact-time operator family and the compact-time source. -/
noncomputable def applyRayFamilyCLM (a b : ℝ) :
    RayOperatorFamily a b→L[ℂ] RayFunctions a b→L[ℂ] RayFunctions a b := by
  let P : RayOperatorFamily a b→ₗ[ℂ] RayFunctions a b→ₗ[ℂ] RayFunctions a b :=
    {toFun:=fun R=>{
      toFun:=applyRayFamily a b R
      map_add':=fun u v=>by apply ContinuousMap.ext;intro t;change R t (u t+v t)=R t (u t)+R t (v t);rw [map_add]
      map_smul':=fun z u=>by apply ContinuousMap.ext;intro t;change R t (z • u t)=z • R t (u t);rw [map_smul]}
     map_add':=fun R S=>by apply LinearMap.ext;intro v;apply ContinuousMap.ext;intro t;change (R t+S t) (v t)=R t (v t)+S t (v t);rfl
     map_smul':=fun z R=>by apply LinearMap.ext;intro v;apply ContinuousMap.ext;intro t;change (z • R t) (v t)=z • R t (v t);rfl}
  exact LinearMap.mkContinuous₂ (𝕜:=ℂ) (𝕜₂:=ℂ) (𝕜₃:=ℂ) (E:=RayOperatorFamily a b) (F:=RayFunctions a b) (G:=RayFunctions a b) (σ₂₃:=RingHom.id ℂ) (σ₁₃:=RingHom.id ℂ)
    P 1 (fun R v=>by change ‖applyRayFamily a b R v‖≤1*‖R‖*‖v‖;simpa only [one_mul] using applyRayFamily_bound a b R v)

theorem applyRayFamilyCLM_apply (a b : ℝ) (R : RayOperatorFamily a b) (v : RayFunctions a b) (t : Icc a b) :
    applyRayFamilyCLM a b R v t=R t (v t) := rfl

/-- Linear gluing with endpoint compensation. When endpoint values match,
this is precisely the piecewise joined history, not an artificial surrogate. -/
noncomputable def analyticHistoryGlue (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (u : HistorySpace a) (v : RayFunctions a b) : HistorySpace b :=
  ⟨fun t=>u (clampInterval 0 a ha t)+v (clampInterval a b hab t)-v ⟨a,le_rfl,hab⟩,by
    exact ((u.continuous.comp ((clampInterval_continuous 0 a ha).comp continuous_subtype_val)).add
      (v.continuous.comp ((clampInterval_continuous a b hab).comp continuous_subtype_val))).sub continuous_const⟩

theorem analyticHistoryGlue_old (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (u : HistorySpace a) (v : RayFunctions a b) (t : Icc 0 a) :
    analyticHistoryGlue a b ha hab u v ⟨t,t.2.1,t.2.2.trans hab⟩=u t := by
  change u (clampInterval 0 a ha t)+v (clampInterval a b hab t)-v ⟨a,le_rfl,hab⟩=_
  rw [clampInterval_of_mem 0 a ha t t.2]
  have hcl : clampInterval a b hab t=⟨a,le_rfl,hab⟩ := by
    apply Subtype.ext
    change max a (min b (t:ℝ))=a
    exact max_eq_left ((min_le_right _ _).trans t.2.2)
  rw [hcl,add_sub_cancel_right]

theorem analyticHistoryGlue_new (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (u : HistorySpace a) (v : RayFunctions a b) (he : v ⟨a,le_rfl,hab⟩=u ⟨a,ha,le_rfl⟩) (t : Icc a b) :
    analyticHistoryGlue a b ha hab u v ⟨t,ha.trans t.2.1,t.2.2⟩=v t := by
  change u (clampInterval 0 a ha t)+v (clampInterval a b hab t)-v ⟨a,le_rfl,hab⟩=_
  rw [clampInterval_of_mem a b hab t t.2]
  have hcl : clampInterval 0 a ha t=⟨a,ha,le_rfl⟩ := by
    apply Subtype.ext
    change max 0 (min a (t:ℝ))=a
    rw [min_eq_left t.2.1,max_eq_right ha]
  rw [hcl,he]
  abel

theorem analyticHistoryGlue_bound (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (u : HistorySpace a) (v : RayFunctions a b) :
    ‖analyticHistoryGlue a b ha hab u v‖≤3*‖(u,v)‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖u (clampInterval 0 a ha t)+v (clampInterval a b hab t)-v ⟨a,le_rfl,hab⟩‖≤_
  have h1 := u.norm_coe_le_norm (clampInterval 0 a ha t)
  have h2 := v.norm_coe_le_norm (clampInterval a b hab t)
  have h3 := v.norm_coe_le_norm (⟨a,le_rfl,hab⟩ : Icc a b)
  have hu : ‖u‖≤‖(u,v)‖ := le_max_left _ _
  have hv : ‖v‖≤‖(u,v)‖ := le_max_right _ _
  exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (le_rfl)).trans (by linarith))

noncomputable def analyticHistoryGlueCLM (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    (HistorySpace a × RayFunctions a b)→L[ℂ] HistorySpace b := by
  let F : (HistorySpace a × RayFunctions a b)→ₗ[ℂ] HistorySpace b :=
    {toFun:=fun x=>analyticHistoryGlue a b ha hab x.1 x.2
     map_add':=fun u v=>by
       apply ContinuousMap.ext
       intro t
       change (u.1 (clampInterval 0 a ha t)+v.1 (clampInterval 0 a ha t))+
         (u.2 (clampInterval a b hab t)+v.2 (clampInterval a b hab t))-
         (u.2 ⟨a,le_rfl,hab⟩+v.2 ⟨a,le_rfl,hab⟩) = _
       change _=(u.1 (clampInterval 0 a ha t)+u.2 (clampInterval a b hab t)-u.2 ⟨a,le_rfl,hab⟩)+
         (v.1 (clampInterval 0 a ha t)+v.2 (clampInterval a b hab t)-v.2 ⟨a,le_rfl,hab⟩)
       abel
     map_smul':=fun z u=>by
       apply ContinuousMap.ext
       intro t
       change z • u.1 (clampInterval 0 a ha t)+z • u.2 (clampInterval a b hab t)-z • u.2 ⟨a,le_rfl,hab⟩=
         z • (u.1 (clampInterval 0 a ha t)+u.2 (clampInterval a b hab t)-u.2 ⟨a,le_rfl,hab⟩)
       rw [smul_sub,smul_add]}
  exact LinearMap.mkContinuous (𝕜:=ℂ) (𝕜₂:=ℂ) (E:=HistorySpace a × RayFunctions a b) (F:=HistorySpace b) (σ:=RingHom.id ℂ) F 3
    (fun x=>analyticHistoryGlue_bound a b ha hab x.1 x.2)

theorem analyticHistoryGlueCLM_apply (a b : ℝ) (ha : 0≤a) (hab : a≤b) (u : HistorySpace a) (v : RayFunctions a b) :
    analyticHistoryGlueCLM a b ha hab (u,v)=analyticHistoryGlue a b ha hab u v := rfl

/-- When the endpoints match, cutting off the continuous linear glue is
exactly the joined causal field used in the nonlinear RayState theorem. -/
theorem analyticHistoryGlue_cutoff_eq (a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (u : HistorySpace a) (v : RayFunctions a b) (he : v ⟨a,le_rfl,hab⟩=u ⟨a,ha,le_rfl⟩) :
    segmentCutoff b (ha.trans hab) (analyticHistoryGlue a b ha hab u v)=extendRay (segmentCutoff a ha u) a b hab v := by
  have hz : ∀ t>a,segmentCutoff a ha u t=0 := by
    intro t ht
    rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_le_of_gt ht h.2)]
  have he' : v ⟨a,le_rfl,hab⟩=segmentCutoff a ha u a := he.trans (segmentCutoff_val a ha u ⟨a,ha,le_rfl⟩).symm
  funext t
  by_cases h : t∈Icc 0 b
  · rw [show segmentCutoff b (ha.trans hab) (analyticHistoryGlue a b ha hab u v) t=analyticHistoryGlue a b ha hab u v ⟨t,h⟩ from segmentCutoff_val b (ha.trans hab) _ ⟨t,h⟩]
    by_cases hta : t≤a
    · exact (analyticHistoryGlue_old a b ha hab u v ⟨t,h.1,hta⟩).trans
        ((segmentCutoff_val a ha u ⟨t,h.1,hta⟩).symm.trans (extendRay_old (segmentCutoff a ha u) a b hab v t hta).symm)
    · exact (analyticHistoryGlue_new a b ha hab u v he ⟨t,le_of_not_ge hta,h.2⟩).trans
        (extendRay_step (segmentCutoff a ha u) a b hab v hz he' ⟨t,le_of_not_ge hta,h.2⟩).symm
  · rw [segmentCutoff,indicator_of_notMem h]
    by_cases ht : t<0
    · exact (extendRay_causal (segmentCutoff a ha u) a b hab ha v (segmentCutoff_causal a ha u) t ht).symm
    · have htb : b<t := by by_contra! h';exact h ⟨le_of_not_gt ht,h'⟩
      exact (extendRay_zero_after (segmentCutoff a ha u) a b hab v hz t htb).symm

end KGActual
#print axioms KGActual.applyRayFamilyCLM_apply
#print axioms KGActual.analyticHistoryGlue_cutoff_eq
