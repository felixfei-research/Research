import ChasmanActualExtendedJets

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 1500000
namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)
variable (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
include hd hs hτ hsD hc hc' hCJ hCI

/-- Both exterior branches match not only values, but the actual derivatives
on the interface sphere. No excluded interface remains. -/
theorem actual_extended_derivatives_positive {r:ℝ} (hr:0<r):
    HasDerivAt M.extρ (M.extA r) r ∧ HasDerivAt M.extA (M.extP r) r := by
  by_cases he:r=1
  · subst r
    have hM:=M.actual_outside_matches hd hs hτ hsD hc hc' hCJ hCI
    have hin:=M.actual_profile_derivatives (r:=1) (by norm_num)
    have hout:=M.actual_outside_derivatives (r:=1) (by norm_num)
    have Hρl : HasDerivWithinAt M.extρ (M.A 1) (Iic 1) 1 := by
      apply hin.1.hasDerivWithinAt.congr_of_mem
      · intro x hx
        exact (M.actual_extended_inside hx).1
      · exact (by simp : (1:ℝ) ∈ Iic 1)
    have HAl : HasDerivWithinAt M.extA (M.P 1) (Iic 1) 1 := by
      apply hin.2.hasDerivWithinAt.congr_of_mem
      · intro x hx
        exact (M.actual_extended_inside hx).2.1
      · exact (by simp : (1:ℝ) ∈ Iic 1)
    rw [hM.2.1,hM.2.2] at hout
    have Hρr : HasDerivWithinAt M.extρ (M.A 1) (Ici 1) 1 := by
      apply hout.1.hasDerivWithinAt.congr_of_mem
      · intro x hx
        rcases eq_or_lt_of_le (mem_Ici.mp hx) with E|H
        · subst x; exact (M.actual_extended_inside (r:=1) le_rfl).1.trans hM.1.symm
        · simp [extρ,outsideρ,not_le.mpr H]
      · exact (by simp : (1:ℝ) ∈ Ici 1)
    have HAr : HasDerivWithinAt M.extA (M.P 1) (Ici 1) 1 := by
      apply hout.2.hasDerivWithinAt.congr_of_mem
      · intro x hx
        rcases eq_or_lt_of_le (mem_Ici.mp hx) with E|H
        · subst x; exact (M.actual_extended_inside (r:=1) le_rfl).2.1.trans hM.2.1.symm
        · simp [extA,outsideA,not_le.mpr H]
      · exact (by simp : (1:ℝ) ∈ Ici 1)
    rw [(M.actual_extended_inside (r:=1) le_rfl).2.1,
        (M.actual_extended_inside (r:=1) le_rfl).2.2.1]
    exact ⟨(Hρl.union Hρr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem),
           (HAl.union HAr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)⟩
  · exact M.actual_extended_derivatives_off_interface hr he

theorem actual_matched_trial_jets (x:Fin d→ℝ) (hr:0<actualRadius x) (i j k:Fin d):
    HasDerivAt (fun t=>actualRadialTrial M.extρ (actualRadialCoordinate x j t) i)
       (actualTrialGradient M.extρ M.extA x i j) 0 ∧
    HasDerivAt (fun t=>actualTrialGradient M.extρ M.extA (actualRadialCoordinate x k t) i j)
       (actualTrialHessian M.extρ M.extA M.extP x i j k) 0 := by
  obtain ⟨Dρ,DA⟩:=M.actual_extended_derivatives_positive hd hs hτ hsD hc hc' hCJ hCI hr
  exact ⟨actual_trial_first_derivative _ _ x i j hr Dρ,
    actual_trial_second_derivative _ _ _ x i j k hr Dρ DA⟩

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_extended_derivatives_positive
#print axioms ActualRegularBesselMode.actual_matched_trial_jets
end
end ChasmanFreePlate
