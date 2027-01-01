import RobinLocalizedCore
import RobinDivergentFiberLower
import RobinAnisotropicIntegral
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
def localizedLift (K : DiameterAlignedBody) (β : ℝ) (hβ : 0<β) (u : H1 (alignedRobinRegion K)) :
    H1 (localizedRegion K β hβ):=
  anisotropicNormalizedH1 (alignedRobinRegion K) (localizedCenter K β hβ)
    (alignedLocalizationRadius K β) (alignedThickness K)
    (aligned_localization_radius_pos K hβ) (aligned_thickness_spec K).2.1 u
theorem localized_lift_inner (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) (u v : H1 (alignedRobinRegion K)) :
    ⟪H1Mass (localizedRegion K β hβ) (localizedLift K β hβ u),H1Mass (localizedRegion K β hβ) (localizedLift K β hβ v)⟫_ℝ=
      ⟪H1Mass (alignedRobinRegion K) u,H1Mass (alignedRobinRegion K) v⟫_ℝ :=
  anisotropic_normalized_inner _ _ _ _ _ _ _ _
theorem localized_lift_partial (K : DiameterAlignedBody) {β : ℝ} (hβ : 0<β) (u : H1 (alignedRobinRegion K)) :
    ‖partialMap (localizedRegion K β hβ).carrier 0 (localizedLift K β hβ u).val‖^2=
      (alignedLocalizationRadius K β)^2*‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2 ∧
    ‖partialMap (localizedRegion K β hβ).carrier 1 (localizedLift K β hβ u).val‖^2=
      (alignedThickness K)^2*‖partialMap (alignedRobinRegion K).carrier 1 u.val‖^2 := by
  constructor
  · exact anisotropic_normalized_partial_sq _ _ _ _ _ _ u 0
  · exact anisotropic_normalized_partial_sq _ _ _ _ _ _ u 1
theorem localized_lift_energy (K : DiameterAlignedBody) {β E C : ℝ} (hβ : 0<β) (hC : 0≤C)
    (hR : alignedThickness K≤alignedLocalizationRadius K β)
    (u : H1 (alignedRobinRegion K))
    (hu : WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm : ‖H1Mass (alignedRobinRegion K) u‖=1)
    (hE : (alignedLocalizationRadius K β)^2*(E-alignedThreshold K β)≤C) :
    0≤E-alignedThreshold K β ∧
      ‖localizedLift K β hβ u‖^2≤1+π^2+2*C ∧
      ‖alignedRemainderLp K β (H1Mass (alignedRobinRegion K) u)‖^2≤
        (C/π^2)*(alignedThickness K/alignedLocalizationRadius K β)^2 := by
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let ν:=alignedThreshold K β
  let U:=localizedLift K β hβ u
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have H:=aligned_shifted_physical_lower K hβ (C:=0) (by norm_num) u hu hm
  have h0 : alignedClippedPotential K β 0=fun _=>0:=by funext x;unfold alignedClippedPotential; exact min_eq_left (le_max_left _ _)
  rw [h0] at H
  simp only [zero_mul,integral_zero,add_zero] at H
  have hR0 : 0≤(π^2/e^2)*‖alignedRemainderLp K β (H1Mass J u)‖^2:=by positivity
  have hShift : 0≤E-ν:=(add_nonneg (sq_nonneg _) hR0).trans H
  have hA : r^2*‖partialMap J.carrier 0 u.val‖^2≤C:=
    (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right hR0) H) (sq_nonneg _)).trans hE
  have hQ:=weak_robin_eigen_Q (alignedRobinCentered K) hu
  change robinActualQ (alignedRobinCentered K) β u=E*‖H1Mass J u‖^2 at hQ
  rw [hm,one_pow,mul_one] at hQ
  unfold robinActualQ at hQ
  rw [Fin.sum_univ_two] at hQ
  change ‖partialMap J.carrier 0 u.val‖^2+‖partialMap J.carrier 1 u.val‖^2+β*‖H1Trace (alignedRobinCentered K) u‖^2=E at hQ
  have hV : ‖partialMap J.carrier 1 u.val‖^2≤E:=by linarith [sq_nonneg ‖partialMap J.carrier 0 u.val‖,mul_nonneg hβ.le (sq_nonneg ‖H1Trace (alignedRobinCentered K) u‖)]
  have hν : e^2*ν≤π^2:=by
    have H:=(slice_mu_threshold_bounds hβ he).2
    change ν≤π^2/e^2 at H
    linarith [(le_div_iff₀ (sq_pos_of_pos he)).mp H]
  have hΔ : e^2*(E-ν)≤C:=(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hR 2) hShift).trans hE
  have hV' : e^2*‖partialMap J.carrier 1 u.val‖^2≤π^2+C:=(mul_le_mul_of_nonneg_left hV (sq_nonneg _)).trans (by linarith)
  have hM : ‖H1Mass D U‖^2=1:=by
    rw [←real_inner_self_eq_norm_sq,show ⟪H1Mass D U,H1Mass D U⟫_ℝ=⟪H1Mass J u,H1Mass J u⟫_ℝ from localized_lift_inner K hβ u u,
      real_inner_self_eq_norm_sq,hm,one_pow]
  have hN := bulk_graph_norm_sq D.carrier U.val
  rw [Fin.sum_univ_two] at hN
  change ‖U‖^2=‖H1Mass D U‖^2+(‖partialMap D.carrier 0 U.val‖^2+‖partialMap D.carrier 1 U.val‖^2) at hN
  have hP:=localized_lift_partial K hβ u
  rw [hM,hP.1,hP.2] at hN
  refine ⟨hShift,by change ‖U‖^2≤_;linarith,?_⟩
  have hB : (π^2/e^2)*‖alignedRemainderLp K β (H1Mass J u)‖^2≤E-ν:=by linarith [sq_nonneg ‖partialMap J.carrier 0 u.val‖]
  have hB' := (mul_le_mul_of_nonneg_left hB (sq_nonneg r)).trans hE
  change ‖alignedRemainderLp K β (H1Mass J u)‖^2≤(C/π^2)*(e/r)^2
  have hp : 0<π^2:=sq_pos_of_pos pi_pos
  rw [show (C/π^2)*(e/r)^2=(C*e^2)/(π^2*r^2) by ring]
  apply (le_div_iff₀ (mul_pos hp (sq_pos_of_pos hr))).mpr
  have hB'' : r^2*π^2*‖alignedRemainderLp K β (H1Mass J u)‖^2/e^2≤C:=by convert hB' using 1;ring
  have HH:=(div_le_iff₀ (sq_pos_of_pos he)).mp hB''
  nlinarith
#print axioms localized_lift_inner
#print axioms localized_lift_partial
#print axioms localized_lift_energy
end RobinFull
