import LiebActualSmoothThetaH

/-! Uniform ordinary derivative coefficient bound at fixed positive
denominator and slack, and the sharper r-weighted bound for true
nonnegative input roots. The latter is uniform when κ≤ε. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

theorem actual_smooth_pos_part_loss (κ r : ℝ) (hκ : 0<κ) (hr : 0≤r) :
    r≤actualSmoothPosPart κ r+κ := by
  by_cases h : κ<r
  · rw [(actual_smooth_pos_part_positive_exact κ r hκ h).1]
    linarith
  · linarith only [le_of_not_gt h,(actual_smooth_pos_part_bounds κ r hκ).1]

theorem actual_smooth_theta_h_coefficient_bounds :
    ∃ C : ℝ,0≤C ∧ ∀ δ ε κ r s,0<δ→δ≤1→0<ε→0<κ→
      |actualSmoothThetaR δ ε κ r s|≤C/(actualSmoothPosPart κ r+ε) ∧
      |actualSmoothThetaS δ ε κ r s|≤C/(actualSmoothPosPart κ r+ε) ∧
      |actualSmoothHR δ ε κ r s|≤C/(δ*(actualSmoothPosPart κ r+ε)) ∧
      |actualSmoothHS δ ε κ r s|≤C/(δ*(actualSmoothPosPart κ r+ε)) := by
  obtain ⟨P,hP,hPj⟩ := actual_smooth_pos_part_jet_bound
  obtain ⟨M,hM,hMj⟩ := actual_smooth_min_pair_jet_bound
  have hPn : 0≤P := zero_le_one.trans hP
  have hMn : 0≤M := zero_le_one.trans hM
  refine ⟨M+P,add_nonneg hMn hPn,?_⟩
  intro δ ε κ r s hδ hδ1 hε hκ
  let A := actualSmoothPosPart κ r+ε
  have hA : 0<A := add_pos_of_nonneg_of_pos (actual_smooth_pos_part_bounds κ r hκ).1 hε
  have hc : 0≤slackC δ := Real.sqrt_nonneg _
  have hc1 : slackC δ≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg δ])
  have hN := actual_smooth_min_pair_bounds κ r s hκ
  have hq : 0≤actualSmoothMinPair κ r s/A ∧ actualSmoothMinPair κ r s/A≤1 :=
    ⟨div_nonneg hN.1 hA.le,(div_le_one hA).mpr (hN.2.trans (le_add_of_nonneg_right hε.le))⟩
  have hR : |actualSmoothThetaR δ ε κ r s|≤(M+P)/A := by
    change |slackC δ/A*(actualSmoothMinRJet κ r s-(actualSmoothMinPair κ r s/A)*actualSmoothPosPartJet κ r)|≤_
    rw [abs_mul,abs_of_nonneg (div_nonneg hc hA.le)]
    have h1 := abs_sub_le (actualSmoothMinRJet κ r s) 0 ((actualSmoothMinPair κ r s/A)*actualSmoothPosPartJet κ r)
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hq.1] at h1
    have h2 := (mul_le_mul (hq.2) (hPj κ r hκ) (abs_nonneg _) zero_le_one)
    have h3 : |actualSmoothMinRJet κ r s-(actualSmoothMinPair κ r s/A)*actualSmoothPosPartJet κ r|≤M+P :=
      h1.trans (add_le_add (hMj κ r s hκ).1 (by simpa only [one_mul] using h2))
    calc
      _ ≤ slackC δ/A*(M+P) := mul_le_mul_of_nonneg_left h3 (div_nonneg hc hA.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (add_nonneg hMn hPn) hc1) hA.le
  have hS : |actualSmoothThetaS δ ε κ r s|≤(M+P)/A := by
    change |slackC δ/A*actualSmoothMinSJet κ r s|≤_
    rw [abs_mul,abs_of_nonneg (div_nonneg hc hA.le)]
    calc
      _ ≤ slackC δ/A*M := mul_le_mul_of_nonneg_left (hMj κ r s hκ).2 (div_nonneg hc hA.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left hMn hc1).trans (le_add_of_nonneg_right hPn)) hA.le
  have hB := actual_smooth_theta_h_bounds δ ε κ r s hδ hδ1 hε hκ
  have hh : 0<actualSmoothH δ ε κ r s := hδ.trans_le hB.2.2.2.1
  have hratio : |-(actualSmoothTheta δ ε κ r s/actualSmoothH δ ε κ r s)|≤1/δ := by
    rw [abs_neg,abs_of_nonneg (div_nonneg hB.1 hh.le)]
    exact (div_le_div_iff₀ hh hδ).mpr ((mul_le_of_le_one_left hδ.le hB.2.2.1).trans (by simpa only [one_mul] using hB.2.2.2.1))
  refine ⟨hR,hS,?_,?_⟩
  · rw [actualSmoothHR,abs_mul]
    exact (mul_le_mul hratio hR (abs_nonneg _) (by positivity)).trans_eq (by change (1/δ)*((M+P)/A)=(M+P)/(δ*A); field_simp [hδ.ne',hA.ne'] <;> ring)
  · rw [actualSmoothHS,abs_mul]
    exact (mul_le_mul hratio hS (abs_nonneg _) (by positivity)).trans_eq (by change (1/δ)*((M+P)/A)=(M+P)/(δ*A); field_simp [hδ.ne',hA.ne'] <;> ring)

theorem actual_smooth_theta_h_ordinary_and_weighted_bounds :
    ∃ C : ℝ,0≤C ∧ ∀ δ ε κ r s,0<δ→δ≤1→0<ε→0<κ→
      (|actualSmoothThetaR δ ε κ r s|≤C/(δ*ε) ∧ |actualSmoothThetaS δ ε κ r s|≤C/(δ*ε) ∧
       |actualSmoothHR δ ε κ r s|≤C/(δ*ε) ∧ |actualSmoothHS δ ε κ r s|≤C/(δ*ε)) ∧
      (0≤r→κ≤ε→|r*actualSmoothThetaR δ ε κ r s|≤C/δ ∧
       |r*actualSmoothThetaS δ ε κ r s|≤C/δ ∧ |r*actualSmoothHR δ ε κ r s|≤C/δ ∧
       |r*actualSmoothHS δ ε κ r s|≤C/δ) := by
  obtain ⟨C,hC,hB⟩ := actual_smooth_theta_h_coefficient_bounds
  refine ⟨C,hC,?_⟩
  intro δ ε κ r s hδ hδ1 hε hκ
  let A := actualSmoothPosPart κ r+ε
  have hA : 0<A := add_pos_of_nonneg_of_pos (actual_smooth_pos_part_bounds κ r hκ).1 hε
  have hεA : ε≤A := by unfold A; linarith only [(actual_smooth_pos_part_bounds κ r hκ).1]
  obtain ⟨hR,hS,hHR,hHS⟩ := hB δ ε κ r s hδ hδ1 hε hκ
  have h' : C/A≤C/(δ*A) := div_le_div_of_nonneg_left hC (mul_pos hδ hA) (mul_le_of_le_one_left hA.le hδ1)
  have h'' : C/(δ*A)≤C/(δ*ε) := div_le_div_of_nonneg_left hC (mul_pos hδ hε) (mul_le_mul_of_nonneg_left hεA hδ.le)
  refine ⟨⟨hR.trans (h'.trans h''),hS.trans (h'.trans h''),hHR.trans h'',hHS.trans h''⟩,?_⟩
  intro hr hk
  have hRA : r≤A := (actual_smooth_pos_part_loss κ r hκ hr).trans (add_le_add_left hk _)
  have hw : r*(C/(δ*A))≤C/δ := by
    rw [show r*(C/(δ*A))=(r/A)*(C/δ) by ring]
    exact mul_le_of_le_one_left (div_nonneg hC hδ.le) ((div_le_one hA).mpr hRA)
  have hb (z : ℝ) (hz : |z|≤C/(δ*A)) : |r*z|≤C/δ := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hz hr).trans hw
  exact ⟨hb _ (hR.trans h'),hb _ (hS.trans h'),hb _ hHR,hb _ hHS⟩

#print axioms actual_smooth_pos_part_loss
#print axioms actual_smooth_theta_h_coefficient_bounds
#print axioms actual_smooth_theta_h_ordinary_and_weighted_bounds
end LiebFiniteSpinSewing
