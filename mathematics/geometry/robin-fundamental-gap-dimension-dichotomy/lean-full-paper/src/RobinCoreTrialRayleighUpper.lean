import RobinCoreTrialAxialIntegrated
import RobinCoreTrialBoundaryIntegrated
import RobinCoreTrialTransverseReadout
import RobinCoreTrialMassLower
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
def coreShiftUpper (A:ℝ):=4+8*(2*A+2*(144*π)^2+256*(1+π/2)^2)
theorem core_trial_rayleigh_upper (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g) (hCont:Continuous (physicalCoreTrial K β hβ g))
    (hZero:∀ x∉Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),∀ᶠ t in 𝓝 x,g t=0)
    {A:ℝ} (hA:0≤A)
    (hRatio:(∫ x in Ioo (0:ℝ) 1,(deriv g x)^2)≤A/(alignedLocalizationRadius K β)^2*(∫ x in Ioo (0:ℝ) 1,(g x)^2))
    (u:H1 (alignedRobinRegion K))
    (hm:(H1Mass (alignedRobinRegion K) u:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] physicalCoreTrial K β hβ g)
    (ht:(H1Trace (alignedRobinCentered K) u:Point 2→ℝ)=ᵐ[surfaceMeasure (alignedRobinCentered K)] physicalCoreTrial K β hβ g)
    (hp:∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i u.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
      fun z=>lineDeriv ℝ (physicalCoreTrial K β hβ g) z (EuclideanSpace.single i 1)) :
    robinActualQ (alignedRobinCentered K) β u≤
      (alignedThreshold K β+coreShiftUpper A/(alignedLocalizationRadius K β)^2)*‖H1Mass (alignedRobinRegion K) u‖^2 := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let ν:=alignedThreshold K β
  let N:=‖H1Mass (alignedRobinRegion K) u‖^2
  let G:=∫ x in Ioo (0:ℝ) 1,(g x)^2
  let B:=2*A+2*(144*π)^2+256*(1+π/2)^2
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hG:0≤G:=integral_nonneg (fun _=>sq_nonneg _)
  have hB:0≤B:=by dsimp [B];positivity
  have hSupp (x:ℝ) (hx:x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)):g x=0 :=
    by
    have H:∀ᶠ t in 𝓝 x,g t=0:=hZero x (fun h=>hx (Ioo_subset_Icc_self h))
    exact Filter.Eventually.self_of_nhds (p:=fun t=>g t=0) H
  have hN:=physical_core_trial_mass K hβ hSupp u hm
  have hL:=physical_core_trial_mass_lower K hβ hLarge hg.continuous hSupp u hm
  have hE : e*G≤8*N:=by change e/8*G≤N at hL;nlinarith
  have hAx:=core_trial_axial_integrated K hβ hLarge hg hZero u (hp 0)
  have hAx' : ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2≤e*((2*A+2*(144*π)^2)/r^2)*G:=by
    have H:=mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ)≤2)) (le_refl (2*(144*π/r)^2*G))) he.le
    apply hAx.trans
    change e*(2*(∫ x in Ioo (0:ℝ) 1,(deriv g x)^2)+2*(144*π/r)^2*G)≤_
    exact H.trans_eq (by ring)
  have hBd:=core_trial_boundary_integrated K hβ hLarge hg.continuous hSupp hCont u ht
  have hTr:=physical_core_trial_transverse K hβ hSupp hCont u (hp 1)
  have hPot:=core_trial_potential_upper K hβ hSupp (physical_core_trial_slice_mass_integrable K hβ hSupp u hm)
  rw [←hN] at hPot
  have hTerm : robinActualQ (alignedRobinCentered K) β u≤(ν+4/r^2)*N+(B/r^2)*e*G:=by
    unfold robinActualQ;rw [Fin.sum_univ_two]
    change ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2+
      ‖partialMap (alignedRobinRegion K).carrier 1 u.val‖^2+
        β*‖H1Trace (alignedRobinCentered K) u‖^2≤_
    dsimp [B]
    have hEq : e*((2*A+2*(144*π)^2)/r^2)*G+
        (256*(1+π/2)^2*e/r^2)*G=(2*A+2*(144*π)^2+256*(1+π/2)^2)/r^2*e*G:=by ring
    linarith only [hAx',hBd,hTr,hPot,hEq]
  apply hTerm.trans
  have H:=mul_le_mul_of_nonneg_left hE (div_nonneg hB (sq_nonneg r))
  change _≤(ν+coreShiftUpper A/r^2)*N
  unfold coreShiftUpper
  change _≤(ν+(4+8*B)/r^2)*N
  calc
    _=(ν+4/r^2)*N+(B/r^2)*(e*G):=by ring
    _≤(ν+4/r^2)*N+(B/r^2)*(8*N):=add_le_add_left H _
    _=_:=by ring
#print axioms core_trial_rayleigh_upper
end RobinFull
