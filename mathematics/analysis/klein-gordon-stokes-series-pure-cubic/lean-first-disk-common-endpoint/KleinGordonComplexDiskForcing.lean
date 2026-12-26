import KleinGordonDiskResonantLoss

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem actual_complex_cutoff_source_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (b : ℝ)
    (hb : 0≤b) (hu : ‖p‖*b<firstOddResonance) :
    Continuous (rayNonlinear (shiftedOddCoefficient c) (rayHistory (complexDiskRayField c C q hc3 hC hq hc p) b)) := by
  let f := complexDiskRayField c C q hc3 hC hq hc p
  have hfc := complexDiskRayField_causal c C q hc3 hC hq hc p
  have hBI := complexDiskRayHistory_bounded c C q hc3 hC hq hc p b hb hu
  have hreg := rayHistory_continuous_away_endpoints f b hfc
    (complexDiskRayField_continuous c C q hc3 hC hq hc p b hb hu)
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  exact actual_rayNonlinear_continuous _ hBI (rayHistory_causal f hfc b) b hreg _ L hL hcoef

theorem actual_complex_source_continuousOn (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (b : ℝ)
    (hb : 0≤b) (hu : ‖p‖*b<firstOddResonance) :
    ContinuousOn (rayNonlinear (shiftedOddCoefficient c) (complexDiskRayField c C q hc3 hC hq hc p)) (Icc 0 b) := by
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let d := shiftedOddCoefficient c
  have hfc := complexDiskRayField_causal c C q hc3 hC hq hc p
  have he := rayNonlinear_agreeThrough d f (rayHistory f b) b hfc (rayHistory_causal f hfc b) (rayHistory_agree f b)
  exact (actual_complex_cutoff_source_continuous c C q hc3 hC hq hc p b hb hu).continuousOn.congr (fun t ht=>he t ht.2)

theorem actual_complex_source_split (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (a t : ℝ) (ha : 0≤a) (hat : a≤t) (ht : ‖p‖*t<firstOddResonance) (ht2 : t≤2*a) :
    let f := complexDiskRayField c C q hc3 hC hq hc p
    let d := shiftedOddCoefficient c
    rayNonlinear d f t=rayNonlinear d (rayHistory f a) t+
      ∫ s in a..t,wienerConvolution (f s) (rayDerivativeKernel d (rayHistory f a) (t-s)) := by
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let d := shiftedOddCoefficient c
  let k := rayHistory f t
  have ht0 := ha.trans hat
  have hfc := complexDiskRayField_causal c C q hc3 hC hq hc p
  have hkc := rayHistory_causal f hfc t
  have hk := complexDiskRayHistory_bounded c C q hc3 hC hq hc p t ht0 ht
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
#print axioms KGActual.actual_complex_source_continuousOn
#print axioms KGActual.actual_complex_source_split
