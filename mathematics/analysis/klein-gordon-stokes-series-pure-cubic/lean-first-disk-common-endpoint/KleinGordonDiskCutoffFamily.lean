import KleinGordonUniformDiskSource

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

abbrev ClosedFirstDisk := Metric.closedBall (0:ℂ) firstOddResonance

theorem closedFirstDisk_norm (p : ClosedFirstDisk) : ‖(p:ℂ)‖≤firstOddResonance := by
  have h := p.2
  change dist (p:ℂ) 0≤firstOddResonance at h
  rw [dist_zero_right] at h
  exact h

/-- Actual scaled cutoff histories vary continuously as the direction
runs through the closed first-resonance disk, provided their time cutoff
is strictly inside the first singular radius. -/
noncomputable def closedDiskHistoryFamily (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0≤a) (ha1 : a<1) : C(ClosedFirstDisk,HistorySpace a) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let Z : ClosedFirstDisk × Icc 0 a → ℂ := fun x => ((x.2:ℝ):ℂ)*(x.1:ℂ)
  have hZ : Continuous Z := by fun_prop
  have hZdisk : ∀ x : ClosedFirstDisk × Icc 0 a, ‖Z x‖<firstOddResonance := by
    intro x
    have hμ := firstOddResonance_range
    have he : ‖Z x‖≤firstOddResonance*a := by
      simp only [Z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x.2.2.1]
      exact (mul_le_mul x.2.2.2 (closedFirstDisk_norm x.1) (norm_nonneg _) ha).trans_eq (mul_comm _ _)
    exact he.trans_lt (by nlinarith [mul_pos (show 0<firstOddResonance by linarith [hμ.1]) (sub_pos.mpr ha1)])
  have hUZ : Continuous (U ∘ Z) := by
    apply ContinuousOn.comp_continuous (s:={z:ℂ | ‖z‖<firstOddResonance}) _ hZ hZdisk
    intro z hz
    exact (actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc z hz).continuousAt.continuousWithinAt
  let F : C(ClosedFirstDisk × Icc 0 a,Wiener) := ⟨fun x=>(x.1:ℂ) • U (Z x),(continuous_subtype_val.comp continuous_fst).smul hUZ⟩
  exact F.curry

theorem closedDiskHistoryFamily_apply (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0≤a) (ha1 : a<1) (p : ClosedFirstDisk) (t : Icc 0 a) :
    closedDiskHistoryFamily c C q hc3 hC hq hc a ha ha1 p t =
      (p:ℂ) • diskExtendedBorel c C q hc3 hC hq hc (((t:ℝ):ℂ)*(p:ℂ)) := rfl

theorem closedDiskHistoryFamily_cutoff (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0≤a) (ha1 : a<1) (p : ClosedFirstDisk) :
    segmentCutoff a ha (closedDiskHistoryFamily c C q hc3 hC hq hc a ha ha1 p)=
      rayHistory (complexDiskRayField c C q hc3 hC hq hc (p:ℂ)) a := by
  funext t
  by_cases ht0 : t<0
  · rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>not_le_of_gt ht0 h.1),
      rayHistory,indicator_of_mem (show t∈Iic a from ht0.le.trans ha),complexDiskRayField,if_neg (not_le.mpr ht0)]
  · by_cases hta : t≤a
    · have ht : t∈Icc 0 a := ⟨le_of_not_gt ht0,hta⟩
      rw [show segmentCutoff a ha (closedDiskHistoryFamily c C q hc3 hC hq hc a ha ha1 p) t=
        closedDiskHistoryFamily c C q hc3 hC hq hc a ha ha1 p ⟨t,ht⟩ from segmentCutoff_val a ha _ ⟨t,ht⟩,
        closedDiskHistoryFamily_apply,rayHistory,indicator_of_mem (show t∈Iic a from hta),complexDiskRayField,if_pos ht.1]
    · rw [segmentCutoff,indicator_of_notMem (show t∉Icc 0 a from fun h=>hta h.2),
         rayHistory,indicator_of_notMem (show t∉Iic a from hta)]

theorem closedDiskHistory_source_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0≤a) (ha1 : a<1) :
    Continuous (fun p : ClosedFirstDisk=>rayNonlinear (shiftedOddCoefficient c)
      (rayHistory (complexDiskRayField c C q hc3 hC hq hc (p:ℂ)) a) 1) := by
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let H := closedDiskHistoryFamily c C q hc3 hC hq hc a ha ha1
  let B := actualHistorySource a 1 ha zero_le_one (shiftedOddCoefficient c)
  have hB : Continuous B := continuous_iff_continuousAt.2
    (fun u=>(actualHistorySource_entire a 1 ha zero_le_one _ L hL hcoef u).continuousAt)
  let e : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have h := (ContinuousMap.evalCLM ℂ e).continuous.comp (hB.comp H.continuous)
  convert h using 1
  funext p
  change rayNonlinear (shiftedOddCoefficient c) (rayHistory (complexDiskRayField c C q hc3 hC hq hc (p:ℂ)) a) 1=B (H p) e
  rw [actualHistorySource_matches a 1 ha zero_le_one _ L hL hcoef,closedDiskHistoryFamily_cutoff]
  
theorem closedDiskHistory_kernel_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 0≤a) (ha1 : a<1) (w : ℝ) (hw : w∈Icc 0 1) :
    Continuous (fun p : ClosedFirstDisk=>rayDerivativeKernel (shiftedOddCoefficient c)
      (rayHistory (complexDiskRayField c C q hc3 hC hq hc (p:ℂ)) a) w) := by
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let H := closedDiskHistoryFamily c C q hc3 hC hq hc a ha ha1
  let B := actualHistoryKernel a 1 ha zero_le_one (shiftedOddCoefficient c)
  have hB : Continuous B := continuous_iff_continuousAt.2
    (fun u=>(actualHistoryKernel_entire a 1 ha zero_le_one _ L hL hcoef u).continuousAt)
  let e : Icc (0:ℝ) 1 := ⟨w,hw⟩
  have h := (ContinuousMap.evalCLM ℂ e).continuous.comp (hB.comp H.continuous)
  convert h using 1
  funext p
  change rayDerivativeKernel (shiftedOddCoefficient c) (rayHistory (complexDiskRayField c C q hc3 hC hq hc (p:ℂ)) a) w=B (H p) e
  rw [actualHistoryKernel_matches a 1 ha zero_le_one _ L hL hcoef,closedDiskHistoryFamily_cutoff]

end KGActual
#print axioms KGActual.closedDiskHistory_source_continuous
#print axioms KGActual.closedDiskHistory_kernel_continuous
