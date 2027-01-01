import RobinCoreBumpRatio
import RobinCoreTrialRayleighUpper
import RobinNonorthogonalTrial
import RobinBoundedPrimitive
noncomputable section
open Set Filter MeasureTheory Real BigOperators
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem core_bump_physical_exists (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β) (a b:ℝ):
    ∃ u:H1 (alignedRobinRegion K),
      (H1Mass (alignedRobinRegion K) u:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] physicalCoreTrial K β hβ (coreBumpCombo K β hβ a b) ∧
      robinActualQ (alignedRobinCentered K) β u≤
        (alignedThreshold K β+coreShiftUpper coreBumpRatioConstant/(alignedLocalizationRadius K β)^2)*‖H1Mass (alignedRobinRegion K) u‖^2 ∧
      (alignedThickness K/8)*(alignedLocalizationRadius K β/4)*boundedTrialMassMin*(a^2+b^2)≤‖H1Mass (alignedRobinRegion K) u‖^2 := by
  let g:=coreBumpCombo K β hβ a b
  have hg:=core_bump_combo_smooth K hβ a b
  have hComp:=core_bump_combo_compact K hβ a b
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hComp hg le_rfl
  obtain ⟨C,hC,hB⟩:=continuous_compact_abs_bound hg.continuous hComp
  obtain ⟨B,hB'⟩:=physical_core_trial_lipschitz K hβ hLarge hL hC hB
  obtain ⟨u,hm,ht,hp⟩:=physical_core_trial_H1 K hβ hLarge hL hC hB
  have hZero:=core_bump_combo_zero_near_outside K hβ a b
  have hQ:=core_trial_rayleigh_upper K hβ hLarge hg hB'.continuous hZero core_bump_ratio_nonneg (core_bump_ratio K hβ a b) u hm ht hp
  refine ⟨u,hm,hQ,?_⟩
  have hS (x:ℝ) (hx:x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)):g x=0:=
    Filter.Eventually.self_of_nhds (p:=fun t=>g t=0) (hZero x fun h=>hx (Ioo_subset_Icc_self h))
  have hMass:=physical_core_trial_mass_lower K hβ hLarge hg.continuous hS u hm
  rw [(core_bump_integrals K hβ a b).1] at hMass
  have hM := bounded_trial_combo_mass_lower a b
  have hC0:0≤alignedThickness K/8:=div_nonneg (aligned_thickness_spec K).2.1.le (by norm_num)
  have hR0:0≤alignedLocalizationRadius K β/4:=div_nonneg (aligned_localization_radius_pos K hβ).le (by norm_num)
  calc
    _=(alignedThickness K/8)*((alignedLocalizationRadius K β/4)*(boundedTrialMassMin*(a^2+b^2))):=by ring
    _≤_ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hR0) hC0).trans hMass
theorem core_bump_trial_linear (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b:ℝ) (z:Point 2):
    physicalCoreTrial K β hβ (coreBumpCombo K β hβ a b) z=
      a*physicalCoreTrial K β hβ (coreBumpCombo K β hβ 1 0) z+
      b*physicalCoreTrial K β hβ (coreBumpCombo K β hβ 0 1) z := by
  unfold physicalCoreTrial clampedModeTrial coreBumpCombo boundedTrialCombo
  ring
theorem divergent_trial_actual_second_upper (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β) :
    robinEigenvalue (alignedRobinCentered K) β 1≤
      alignedThreshold K β+coreShiftUpper coreBumpRatioConstant/(alignedLocalizationRadius K β)^2 := by
  let J:=alignedRobinRegion K
  let E:=alignedThreshold K β+coreShiftUpper coreBumpRatioConstant/(alignedLocalizationRadius K β)^2
  have hE0:0≤E:=by
    unfold E coreShiftUpper
    have hC:=core_bump_ratio_nonneg
    exact add_nonneg (aligned_threshold_pos K hβ).le (div_nonneg (by positivity) (sq_nonneg _))
  obtain ⟨u,hu,hQ0,hM0⟩:=core_bump_physical_exists K hβ hLarge 1 0
  obtain ⟨v,hv,hQ1,hM1⟩:=core_bump_physical_exists K hβ hLarge 0 1
  let U:Fin 2→H1 J:=![u,v]
  have hJoin (a b:ℝ) : ∃ w:H1 J,w=a•u+b•v ∧
      robinActualQ (alignedRobinCentered K) β w≤E*‖H1Mass J w‖^2 ∧
      (alignedThickness K/8)*(alignedLocalizationRadius K β/4)*boundedTrialMassMin*(a^2+b^2)≤‖H1Mass J w‖^2 := by
    obtain ⟨w,hw,hQ,hM⟩:=core_bump_physical_exists K hβ hLarge a b
    refine ⟨w,?_,hQ,hM⟩
    apply actual_H1_mass_injective J
    change H1Mass J w=H1Mass J (a•u+b•v)
    rw [map_add,map_smul,map_smul]
    apply Lp.ext
    filter_upwards [hw,hu,hv,Lp.coeFn_add (a•H1Mass J u) (b•H1Mass J v),Lp.coeFn_smul a (H1Mass J u),Lp.coeFn_smul b (H1Mass J v)] with z hW hU hV hAdd hA hB
    rw [hW,core_bump_trial_linear K hβ a b,hAdd,Pi.add_apply,hA,hB,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hU,hV]
  apply robin_nonorthogonal_trial (alignedRobinCentered K) hβ.le 1 hE0 U
  · intro a ha h0
    rw [Fin.sum_univ_two] at h0
    change a 0•u+a 1•v=0 at h0
    obtain ⟨w,hw,hQ,hM⟩:=hJoin (a 0) (a 1)
    rw [hw,h0,map_zero,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at hM
    have hC:0<(alignedThickness K/8)*(alignedLocalizationRadius K β/4)*boundedTrialMassMin:=
      mul_pos (mul_pos (div_pos (aligned_thickness_spec K).2.1 (by norm_num)) (div_pos (aligned_localization_radius_pos K hβ) (by norm_num))) bounded_trial_mass_min_pos
    have H:=nonpos_of_mul_nonpos_right hM hC
    apply ha;funext i;fin_cases i
    · change a 0=0;nlinarith [sq_nonneg (a 1)]
    · change a 1=0;nlinarith [sq_nonneg (a 0)]
  · intro a
    rw [Fin.sum_univ_two]
    obtain ⟨w,hw,hQ,hM⟩:=hJoin (a 0) (a 1)
    change robinActualQ (alignedRobinCentered K) β (a 0•u+a 1•v)≤E*‖H1Mass J (a 0•u+a 1•v)‖^2
    rw [←hw];exact hQ
#print axioms core_bump_physical_exists
#print axioms core_bump_trial_linear
#print axioms divergent_trial_actual_second_upper
end RobinFull
