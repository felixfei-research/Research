import KleinGordonRayStateFromVolterra

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Restrict a genuine continuous causal nonlinear ray solution to a
finite segment. The cutoff does not change any earlier source value. -/
theorem rayState_cutoff (c : ℕ→ℂ) (p : ℂ) (b : ℝ) (hb : 0≤b)
    (f : ℝ→Wiener) (hfc : Causal f) (hfo : RayOdd f) (hcont : ContinuousOn f (Icc 0 b))
    (he : ∀ t∈Icc 0 b,∀ n:ℤ,((p*(t:ℂ))^2-((n:ℂ)^2-1))*f t n=rayNonlinear c f t n) :
    RayState c p b (rayHistory f b) := by
  let u : RayFunctions 0 b := ⟨fun t=>f t,continuousOn_iff_continuous_restrict.mp hcont⟩
  have hcut : rayHistory f b= (Icc 0 b).indicator (fun t=>u (clampInterval 0 b hb t)) := by
    funext t
    by_cases ht0 : t<0
    · rw [rayHistory,indicator_of_notMem (show t∉Icc 0 b from fun h=>not_le_of_gt ht0 h.1)]
      by_cases htb : t≤b
      · rw [indicator_of_mem (show t∈Iic b from htb),hfc t ht0]
      · rw [indicator_of_notMem (show t∉Iic b from htb)]
    · by_cases htb : t≤b
      · have hm : t∈Icc 0 b := ⟨le_of_not_gt ht0,htb⟩
        rw [rayHistory,indicator_of_mem (show t∈Iic b from htb),indicator_of_mem hm,clampInterval_of_mem 0 b hb t hm]
        rfl
      · rw [rayHistory,indicator_of_notMem (show t∉Iic b from htb),indicator_of_notMem (show t∉Icc 0 b from fun h=>htb h.2)]
  have hcutC := rayHistory_causal f hfc b
  have hcutA := rayHistory_agree f b
  have hsrc := rayNonlinear_agreeThrough c f (rayHistory f b) b hfc hcutC hcutA
  have hBI : BoundedIntegrable (rayHistory f b) := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hf : Integrable ((Icc 0 b).indicator f) := (integrable_indicator_iff measurableSet_Icc).2 hcont.integrableOn_Icc
    have heq : rayHistory f b=(Icc 0 b).indicator f := by
      funext t
      by_cases ht0 : t<0
      · rw [rayHistory,indicator_of_notMem (show t∉Icc 0 b from fun h=>not_le_of_gt ht0 h.1)]
        by_cases htb : t≤b
        · rw [indicator_of_mem (show t∈Iic b from htb),hfc t ht0]
        · rw [indicator_of_notMem (show t∉Iic b from htb)]
      · by_cases htb : t≤b
        · rw [rayHistory,indicator_of_mem (show t∈Iic b from htb),indicator_of_mem (show t∈Icc 0 b from ⟨le_of_not_gt ht0,htb⟩)]
        · rw [rayHistory,indicator_of_notMem (show t∉Iic b from htb),indicator_of_notMem (show t∉Icc 0 b from fun h=>htb h.2)]
    rw [heq]
    refine ⟨hf,max B 0,le_max_right _ _,?_⟩
    intro t
    by_cases ht : t∈Icc 0 b
    · rw [indicator_of_mem ht]
      exact (hB t ht).trans (le_max_left _ _)
    · rw [indicator_of_notMem ht,norm_zero]
      exact le_max_right _ _
  refine ⟨hBI,hcutC,?_,hcont.congr (fun t ht=>(hcutA t ht.2).symm),?_,?_⟩
  · intro t ht
    rw [rayHistory,indicator_of_notMem (show t∉Iic b from not_le.mpr ht)]
  · intro t n hn
    by_cases ht : t≤b
    · rw [←hcutA t ht,hfo t n hn]
    · rw [rayHistory,indicator_of_notMem (show t∉Iic b from ht)]
      rfl
  · intro t ht n
    rw [←hcutA t ht.2,←hsrc t ht.2]
    exact he t ht n

/-- Any actual enlarged RayState that agrees with the old history supplies
the very same linear Volterra source equation on the new step. -/
theorem actual_rayState_to_volterra (c : ℕ→ℂ) (p : ℂ) (hp : p.im≠0)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb2 : b≤2*a)
    (g f : ℝ→Wiener) (hg : RayState c p a g) (hf : RayState c p b f) (he : AgreeThrough f g a)
    (L : ℝ) (hL : 1≤L) (hc : ∀ n,‖c n‖≤L^(n+1)) :
    ∃ G : RayFunctions a b, (∀ t : Icc a b,f t=rayInverseCLM p t a ha t.2.1 hp (G t)) ∧
      ∀ t : Icc a b,G t=rayNonlinear c g t+
        ∫ s in a..(t:ℝ),wienerConvolution (rayDerivativeKernel c g ((t:ℝ)-s))
          (rayInverseCLM p (clampInterval a b hab s) a ha (clampInterval a b hab s).2.1 hp (G (clampInterval a b hab s))) := by
  have hhist : rayHistory f b=f := by
    funext t
    by_cases ht : t≤b
    · exact (rayHistory_agree f b t ht).symm
    · rw [rayHistory,indicator_of_notMem (show t∉Iic b from ht),hf.cutoff t (lt_of_not_ge ht)]
  have hreg := rayHistory_continuous_away_endpoints f b hf.causal hf.continuous
  rw [hhist] at hreg
  let G : RayFunctions a b := ⟨fun t=>rayNonlinear c f t,
    (actual_rayNonlinear_continuous f hf.bounded hf.causal b hreg c L hL hc).comp continuous_subtype_val⟩
  have hfG : ∀ t : Icc a b,f t=rayInverseCLM p t a ha t.2.1 hp (G t) := by
    intro t
    ext n
    by_cases hn : n%2=1
    · change f t n=rayInverseCLM p t a ha t.2.1 hp (rayNonlinear c f t) n
      rw [rayInverseCLM_apply,←hf.equation t ⟨ha.le.trans t.2.1,t.2.2⟩ n,←mul_assoc,mul_comm (rayInverseMultiplier (p*((t:ℝ):ℂ)) n),rayInverseMultiplier_exact p t (ha.trans_le t.2.1) hp n hn,one_mul]
    · rw [hf.odd t n hn,rayInverse_even_zero p t a ha t.2.1 hp _ n hn]
  have hecut : rayHistory f a=g := by
    funext t
    by_cases ht : t≤a
    · rw [←rayHistory_agree f a t ht,he t ht]
    · rw [rayHistory,indicator_of_notMem (show t∉Iic a from ht),hg.cutoff t (lt_of_not_ge ht)]
  obtain ⟨hi,B,hB,hfb⟩ := hf.bounded
  let M := max L (max B b)
  have hM : 1≤M := hL.trans (le_max_left _ _)
  have hBM : B≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hbM : b≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hLM : L≤M := le_max_left _ _
  have hcoef : ∀ n,‖c n‖≤M^(n+1) := fun n=>(hc n).trans (pow_le_pow_left₀ (by linarith) hLM _)
  refine ⟨G,hfG,?_⟩
  intro t
  change rayNonlinear c f t=_
  rw [actual_ray_known_history_forcing f hf.bounded hf.causal a M ha.le hM (fun s _=>(hfb s).trans hBM) c hcoef t ⟨t.2.1,t.2.2.trans hbM⟩ (t.2.2.trans hb2),hecut]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.2.1] at hs
  have hsb : s∈Icc a b := ⟨hs.1,hs.2.trans t.2.2⟩
  dsimp only
  rw [clampInterval_of_mem a b hab s hsb,show f s=rayInverseCLM p s a ha hsb.1 hp (G ⟨s,hsb⟩) from hfG ⟨s,hsb⟩,wienerConvolution_comm]

end KGActual
#print axioms KGActual.rayState_cutoff
#print axioms KGActual.actual_rayState_to_volterra
