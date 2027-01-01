import RobinLocalizedLiftEnergy
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem localized_trace_energy (K:DiameterAlignedBody) {β E C:ℝ} (hβ:0<β)
    (hR:alignedThickness K≤alignedLocalizationRadius K β)
    (u:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm:‖H1Mass (alignedRobinRegion K) u‖=1)
    (hE:(alignedLocalizationRadius K β)^2*(E-alignedThreshold K β)≤C) :
    β*(alignedThickness K)^2*‖H1Trace (alignedRobinCentered K) u‖^2≤π^2+C := by
  let J:=alignedRobinRegion K
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let ν:=alignedThreshold K β
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have H:=aligned_shifted_physical_lower K hβ (C:=0) (by norm_num) u hu hm
  have h0 : alignedClippedPotential K β 0=fun _=>0:=by funext x;unfold alignedClippedPotential; exact min_eq_left (le_max_left _ _)
  rw [h0] at H
  simp only [zero_mul,integral_zero,add_zero] at H
  have hR0 : 0≤(π^2/e^2)*‖alignedRemainderLp K β (H1Mass J u)‖^2:=by positivity
  have hShift : 0≤E-ν:=(add_nonneg (sq_nonneg _) hR0).trans H
  have hQ:=weak_robin_eigen_Q (alignedRobinCentered K) hu
  change robinActualQ (alignedRobinCentered K) β u=E*‖H1Mass J u‖^2 at hQ
  rw [hm,one_pow,mul_one] at hQ
  unfold robinActualQ at hQ
  rw [Fin.sum_univ_two] at hQ
  change ‖partialMap J.carrier 0 u.val‖^2+‖partialMap J.carrier 1 u.val‖^2+β*‖H1Trace (alignedRobinCentered K) u‖^2=E at hQ
  have hV : β*‖H1Trace (alignedRobinCentered K) u‖^2≤E:=by linarith [sq_nonneg ‖partialMap J.carrier 0 u.val‖,sq_nonneg ‖partialMap J.carrier 1 u.val‖]
  have hν : e^2*ν≤π^2:=by
    have H:=(slice_mu_threshold_bounds hβ he).2
    change ν≤π^2/e^2 at H
    linarith [(le_div_iff₀ (sq_pos_of_pos he)).mp H]
  have hΔ : e^2*(E-ν)≤C:=(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hR 2) hShift).trans hE
  have H':=mul_le_mul_of_nonneg_left hV (sq_nonneg e)
  change β*e^2*‖H1Trace (alignedRobinCentered K) u‖^2≤_
  linarith only [H',hν,hΔ]
#print axioms localized_trace_energy
end RobinFull
