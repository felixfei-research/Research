import KleinGordonAnalyticPhysicalSource

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

noncomputable def historyTimeRescaleCLM (a b : ℝ) (ha : 0<a) (hb : 1≤b) :
    HistorySpace b →L[ℂ] HistorySpace a := by
  let T : Icc (0:ℝ) a→Icc (0:ℝ) b := fun t=>⟨(t:ℝ)/a,
    div_nonneg t.2.1 ha.le,(div_le_one ha).2 t.2.2 |>.trans hb⟩
  have hT : Continuous T := (continuous_subtype_val.div_const a).subtype_mk _
  let F : HistorySpace b→ₗ[ℂ] HistorySpace a :=
    {toFun:=fun g=>⟨fun t=>(a:ℂ)⁻¹ • g (T t), continuous_const.smul (g.continuous.comp hT)⟩
     map_add':=fun g h=>by
       apply ContinuousMap.ext;intro t
       change (a:ℂ)⁻¹ • (g (T t)+h (T t))=(a:ℂ)⁻¹ • g (T t)+(a:ℂ)⁻¹ • h (T t)
       exact smul_add _ _ _
     map_smul':=fun z g=>by
       apply ContinuousMap.ext;intro t
       change (a:ℂ)⁻¹ • (z • g (T t))=z • ((a:ℂ)⁻¹ • g (T t))
       exact smul_comm _ _ _}
  exact LinearMap.mkContinuous (𝕜:=ℂ) (𝕜₂:=ℂ) (E:=HistorySpace b) (F:=HistorySpace a) (σ:=RingHom.id ℂ) F ‖(a:ℂ)⁻¹‖ (fun g=>by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    change ‖(a:ℂ)⁻¹ • g (T t)‖≤_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _))

theorem historyTimeRescaleCLM_apply (a b : ℝ) (ha : 0<a) (hb : 1≤b) (g : HistorySpace b) (t : Icc 0 a) :
    historyTimeRescaleCLM a b ha hb g t=(a:ℂ)⁻¹ • g ⟨(t:ℝ)/a,div_nonneg t.2.1 ha.le,((div_le_one ha).2 t.2.2).trans hb⟩ := rfl

/-- The true scaled history cut at a positive interior fraction of the ray
is holomorphic even on complex direction neighborhoods across the first
resonance, so long as the cutoff itself stays in the pole-free disk. -/
theorem actual_truncated_history_analytic (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0<a) (p0 : ℂ) (hp0 : p0≠0) (hp : a*‖p0‖<firstOddResonance) :
    ∃ V : ℂ→HistorySpace a,AnalyticAt ℂ V p0 ∧ ∀ᶠ p in nhds p0,
      segmentCutoff a ha.le (V p)=rayHistory (complexDiskRayField c C q hc3 hC hq hc p) a := by
  let q0 : ℂ := (a:ℂ)*p0
  have hq00 : q0≠0 := mul_ne_zero (by exact_mod_cast ha.ne') hp0
  have hqD : q0∈FirstOpenDomain := by
    right;change ‖(a:ℂ)*p0‖<firstOddResonance
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using hp
  obtain ⟨s,b,hs,hsb,hb,W,hW,hState⟩ := actual_local_history_family c C q hc3 hC hq hc q0 hqD hq00
  have halign := actual_history_family_aligned c C q hc3 hC hq hc q0 hqD s b hs hsb hb W hW hState
  let P : ℂ→ℂ := fun p=>(a:ℂ)*p
  have hP : AnalyticAt ℂ P p0 := by fun_prop
  let V : ℂ→HistorySpace a := fun p=>historyTimeRescaleCLM a b ha hb (W (P p))
  have hV : AnalyticAt ℂ V p0 :=
    AnalyticAt.comp (g:=historyTimeRescaleCLM a b ha hb) (f:=fun p=>W (P p)) (x:=p0)
      ((historyTimeRescaleCLM a b ha hb).analyticAt _) (AnalyticAt.comp (g:=W) (f:=P) (x:=p0) hW hP)
  refine ⟨V,hV,?_⟩
  have hT := halign.filter_mono (show map P (nhds p0)≤nhds q0 from hP.continuousAt.tendsto)
  filter_upwards [hT] with p hp
  funext t
  by_cases ht0 : t<0
  · rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_le_of_gt ht0 h.1),rayHistory,
      indicator_of_mem (show t∈Iic a from ht0.le.trans ha.le),complexDiskRayField,if_neg (not_le.mpr ht0)]
  · by_cases hta : t≤a
    · have ht : t∈Icc 0 a := ⟨le_of_not_gt ht0,hta⟩
      have ht' : t/a∈Icc 0 1 := ⟨div_nonneg ht.1 ha.le,(div_le_one ha).2 hta⟩
      let tt : Icc 0 b := ⟨t/a,ht'.1,ht'.2.trans hb⟩
      rw [show segmentCutoff a ha.le (V p) t=V p ⟨t,ht⟩ from segmentCutoff_val a ha.le _ ⟨t,ht⟩,
        rayHistory,indicator_of_mem (show t∈Iic a from hta),complexDiskRayField,if_pos ht.1]
      change historyTimeRescaleCLM a b ha hb (W (P p)) ⟨t,ht⟩=_
      rw [historyTimeRescaleCLM_apply]
      change (a:ℂ)⁻¹ • W (P p) tt=_
      have h := hp (t/a) ht'
      rw [show segmentCutoff b (hs.le.trans hsb) (W (P p)) (t/a)=W (P p) tt from segmentCutoff_val b (hs.le.trans hsb) _ tt] at h
      rw [h]
      change (a:ℂ)⁻¹ • ((a:ℂ)*p) • diskExtendedBorel c C q hc3 hC hq hc (((t/a:ℝ):ℂ)*((a:ℂ)*p))=_
      rw [show (((t/a:ℝ):ℂ)*((a:ℂ)*p))=(t:ℂ)*p by push_cast;field_simp [show (a:ℂ)≠0 by exact_mod_cast ha.ne'],
        smul_smul,←mul_assoc,inv_mul_cancel₀ (show (a:ℂ)≠0 by exact_mod_cast ha.ne'),one_mul]
    · rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>hta h.2),
        rayHistory,indicator_of_notMem (show t∉Iic a from hta)]

noncomputable def physicalCutoffForcing (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (a : ℝ) (p : ℂ) : Wiener :=
  p⁻¹ • rayNonlinear (shiftedOddCoefficient c) (rayHistory (complexDiskRayField c C q hc3 hC hq hc p) a) 1

theorem actual_physicalCutoffForcing_analyticAt (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0<a) (p0 : ℂ) (hp0 : p0≠0) (hp : a*‖p0‖<firstOddResonance) :
    AnalyticAt ℂ (physicalCutoffForcing c C q hc3 hC hq hc a) p0 := by
  obtain ⟨V,hV,hcut⟩ := actual_truncated_history_analytic c C q hc3 hC hq hc a ha p0 hp0 hp
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  let B := actualHistorySource a 1 ha.le zero_le_one d
  let e : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have hB : AnalyticAt ℂ (fun p=>B (V p)) p0 :=
    AnalyticAt.comp (f:=V) (actualHistorySource_entire a 1 ha.le zero_le_one d L hL hcoef (V p0)) hV
  have hS : AnalyticAt ℂ (fun p=>B (V p) e) p0 :=
    AnalyticAt.comp (g:=fun w : HistorySpace 1=>w e) (f:=fun p=>B (V p)) (x:=p0)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace 1) (F:=Wiener) (ContinuousMap.evalCLM ℂ e) _) hB
  have hi : AnalyticAt ℂ (fun p:ℂ=>p⁻¹) p0 := analyticAt_id.inv hp0
  apply (hi.smul hS).congr
  filter_upwards [hcut] with p hp
  change p⁻¹ • B (V p) e=_
  rw [actualHistorySource_matches a 1 ha.le zero_le_one d L hL hcoef,hp]
  rfl

end KGActual
#print axioms KGActual.actual_truncated_history_analytic
#print axioms KGActual.actual_physicalCutoffForcing_analyticAt
