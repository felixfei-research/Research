import ChasmanActualExtendedRegular
import ChasmanActualCenterDerivative

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

theorem actual_extended_derivatives_off_interface {r:ℝ} (hr:0<r) (hr1:r≠1):
    HasDerivAt M.extρ (M.extA r) r ∧ HasDerivAt M.extA (M.extP r) r := by
  rcases lt_or_gt_of_ne hr1 with h|h
  · have ⟨Dρ,DA⟩:=M.actual_profile_derivatives ⟨hr.le,h.le⟩
    have E:=M.actual_extended_inside h.le
    rw [E.2.1,E.2.2.1]
    refine ⟨Dρ.congr_of_eventuallyEq ?_,DA.congr_of_eventuallyEq ?_⟩
    · filter_upwards [eventually_lt_nhds h] with t ht
      exact (M.actual_extended_inside ht.le).1
    · filter_upwards [eventually_lt_nhds h] with t ht
      exact (M.actual_extended_inside ht.le).2.1
  · have ⟨Dρ,DA⟩:=M.actual_outside_derivatives hr
    have E(t:ℝ)(ht:1<t):M.extρ t=M.outsideρ t ∧
        M.extA t=M.outsideA t ∧ M.extP t=M.outsideP t:=by
      simp [extρ,extA,extP,outsideρ,outsideA,outsideP,not_le.mpr ht]
    rw [(E r h).2.1,(E r h).2.2]
    refine ⟨Dρ.congr_of_eventuallyEq ?_,DA.congr_of_eventuallyEq ?_⟩
    · filter_upwards [eventually_gt_nhds h] with t ht
      exact (E t ht).1
    · filter_upwards [eventually_gt_nhds h] with t ht
      exact (E t ht).2.1

theorem actual_extended_trial_jets (x:Fin d→ℝ) (hr:0<actualRadius x)
    (hr1:actualRadius x≠1) (i j k:Fin d):
    HasDerivAt (fun t=>actualRadialTrial M.extρ (actualRadialCoordinate x j t) i)
       (actualTrialGradient M.extρ M.extA x i j) 0 ∧
    HasDerivAt (fun t=>actualTrialGradient M.extρ M.extA (actualRadialCoordinate x k t) i j)
       (actualTrialHessian M.extρ M.extA M.extP x i j k) 0 := by
  obtain ⟨Dρ,DA⟩:=M.actual_extended_derivatives_off_interface hr hr1
  exact ⟨actual_trial_first_derivative _ _ x i j hr Dρ,
    actual_trial_second_derivative _ _ _ x i j k hr Dρ DA⟩

theorem actual_extendedρ_positive (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {r:ℝ} (hr:0<r):0<M.extρ r := by
  have ⟨_,_,hγ⟩:=M.actual_moment_signs hs hτ hsD hc hCJ hCI
  by_cases h:r≤1
  · rw [(M.actual_extended_inside h).1]
    have H:=M.actual_JI_signs hd hs hτ hsD hCJ hCI ⟨hr,h⟩
    unfold ρ
    exact add_pos H.1 (mul_pos hγ H.2.2.1)
  · have H:=M.actual_outside_lower hd hs hτ hsD hc hc' hCJ hCI (le_of_not_ge h)
    unfold extρ
    rw [if_neg h]
    change 0<M.outsideρ r
    exact H.1.trans_le H.2

theorem actual_ext_profile_centered (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI) (horig:M.ρ 0=0)
    (μ:Measure (Fin d→ℝ)) [IsFiniteMeasure μ] [NoAtoms μ]
    {R:ℝ} (hR:0≤R) (hSupport:∀ᵐ x ∂μ,actualRadius x≤R)
    (hMass:0<(μ Set.univ).toReal):
    ∃ y:Fin d→ℝ,∀ j,Integrable (fun x=>actualRadialTrial M.extρ (x-y) j) μ ∧
      (∫ x,actualRadialTrial M.extρ (x-y) j ∂μ)=0 := by
  obtain ⟨hpos,hlo⟩:=M.actual_centerρ_uniform_tail hd hs hτ hsD hc hc' hCJ hCI
  obtain ⟨y,hy⟩:=actual_center_all_coordinate_means_zero
    (M.actual_centerρ_continuous hd hs hτ hsD hc hc' hCJ hCI) hR hpos hSupport
    (M.actual_centerρ_nonnegative hd hs hτ hsD hc hc' hCJ hCI horig) hlo hMass
  refine ⟨y,?_⟩
  intro j
  have E:(fun x=>actualRadialTrial M.centerρ (x-y) j)=
      (fun x=>actualRadialTrial M.extρ (x-y) j):=by
    funext x
    unfold actualRadialTrial
    rw [M.actual_centerρ_agrees (actual_radius_nonneg _)]
  rw [←E]
  exact hy j

end ActualRegularBesselMode

#print axioms ActualRegularBesselMode.actual_extended_derivatives_off_interface
#print axioms ActualRegularBesselMode.actual_extended_trial_jets
#print axioms ActualRegularBesselMode.actual_extendedρ_positive
#print axioms ActualRegularBesselMode.actual_ext_profile_centered
end
end ChasmanFreePlate
