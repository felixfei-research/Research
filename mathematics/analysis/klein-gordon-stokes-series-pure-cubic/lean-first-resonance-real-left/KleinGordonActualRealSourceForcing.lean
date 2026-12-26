import KleinGordonRealFirstRay

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem causal_history_bounded_on_segment (f : ℝ→Wiener) (hfc : Causal f)
    (b : ℝ) (_hb : 0≤b) (hcont : ContinuousOn f (Icc 0 b)) : BoundedIntegrable (rayHistory f b) := by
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
      · have hm : t∈Icc 0 b := ⟨le_of_not_gt ht0,htb⟩
        rw [rayHistory,indicator_of_mem (show t∈Iic b from htb),indicator_of_mem hm]
      · rw [rayHistory,indicator_of_notMem (show t∉Iic b from htb),indicator_of_notMem (show t∉Icc 0 b from fun h=>htb h.2)]
  rw [heq]
  refine ⟨hf,max B 0,le_max_right _ _,?_⟩
  intro t
  by_cases ht : t∈Icc 0 b
  · rw [indicator_of_mem ht]
    exact (hB t ht).trans (le_max_left _ _)
  · rw [indicator_of_notMem ht,norm_zero]
    exact le_max_right _ _

theorem actual_real_history_bounded (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (b : ℝ)
    (hb : 0≤b) (hu : b<firstOddResonance) :
    BoundedIntegrable (rayHistory (actualRealBorelRay c C q hc3 hC hq hc) b) :=
  causal_history_bounded_on_segment _ (actualRealBorelRay_causal c C q hc3 hC hq hc) b hb
    ((actualRealBorelRay_continuous c C q hc3 hC hq hc).mono (fun t ht=>⟨ht.1,ht.2.trans_lt hu⟩))

theorem actual_real_cutoff_source_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (b : ℝ)
    (hb : 0≤b) (hu : b<firstOddResonance) :
    Continuous (rayNonlinear (shiftedOddCoefficient c) (rayHistory (actualRealBorelRay c C q hc3 hC hq hc) b)) := by
  let f := actualRealBorelRay c C q hc3 hC hq hc
  have hfc := actualRealBorelRay_causal c C q hc3 hC hq hc
  have hBI := actual_real_history_bounded c C q hc3 hC hq hc b hb hu
  have hreg := rayHistory_continuous_away_endpoints f b hfc
    ((actualRealBorelRay_continuous c C q hc3 hC hq hc).mono (fun t ht=>⟨ht.1,ht.2.trans_lt hu⟩))
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  exact actual_rayNonlinear_continuous _ hBI (rayHistory_causal f hfc b) b hreg _ L hL hcoef

theorem actual_real_source_continuousOn (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (b : ℝ)
    (hb : 0≤b) (hu : b<firstOddResonance) :
    ContinuousOn (rayNonlinear (shiftedOddCoefficient c) (actualRealBorelRay c C q hc3 hC hq hc)) (Icc 0 b) := by
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  have hfc := actualRealBorelRay_causal c C q hc3 hC hq hc
  have he := rayNonlinear_agreeThrough d f (rayHistory f b) b hfc (rayHistory_causal f hfc b) (rayHistory_agree f b)
  exact (actual_real_cutoff_source_continuous c C q hc3 hC hq hc b hb hu).continuousOn.congr (fun t ht=>he t ht.2)

theorem actual_real_source_split (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a t : ℝ) (ha : 0≤a) (hat : a≤t) (ht : t<firstOddResonance) (ht2 : t≤2*a) :
    let f := actualRealBorelRay c C q hc3 hC hq hc
    let d := shiftedOddCoefficient c
    rayNonlinear d f t=rayNonlinear d (rayHistory f a) t+
      ∫ s in a..t,wienerConvolution (f s) (rayDerivativeKernel d (rayHistory f a) (t-s)) := by
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  let k := rayHistory f t
  have ht0 := ha.trans hat
  have hfc := actualRealBorelRay_causal c C q hc3 hC hq hc
  have hkc := rayHistory_causal f hfc t
  have hk := actual_real_history_bounded c C q hc3 hC hq hc t ht0 ht
  obtain ⟨hi,B,hB,hfb⟩ := hk
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let Q := max L (max B t)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hBQ : B≤Q := (le_max_left _ _).trans (le_max_right _ _)
  have htQ : t≤Q := (le_max_right _ _).trans (le_max_right _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hcQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  have he := rayNonlinear_agreeThrough d f k t hfc hkc (rayHistory_agree f t)
  have hsplit := actual_ray_known_history_forcing k ⟨hi,B,hB,hfb⟩ hkc a Q ha hQ
    (fun s _=>(hfb s).trans hBQ) d hcQ t ⟨hat,htQ⟩ ht2
  have hhist : rayHistory k a=rayHistory f a := by
    funext s
    by_cases hs : s≤a
    · exact (rayHistory_agree k a s hs).symm.trans ((rayHistory_agree f t s (hs.trans hat)).symm.trans (rayHistory_agree f a s hs))
    · simp [rayHistory,show s∉Iic a from hs]
  rw [hhist] at hsplit
  change rayNonlinear d f t=rayNonlinear d (rayHistory f a) t+∫ s in a..t,wienerConvolution (f s) (rayDerivativeKernel d (rayHistory f a) (t-s))
  rw [he t le_rfl,hsplit]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hat] at hs
  change wienerConvolution (rayHistory f t s) _=wienerConvolution (f s) _
  rw [←rayHistory_agree f t s hs.2]

end KGActual
#print axioms KGActual.actual_real_source_continuousOn
#print axioms KGActual.actual_real_source_split
