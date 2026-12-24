import LiebActualSmoothSlackAllSlotGraph

/-! For each fixed pair of nonnegative roots, the smooth positive-part
minimum has the exact value and, except for the genuine zero-root
locality, the exact Cartesian branch derivative for all sufficiently
small κ. This is stronger than a formal pointwise derivative heuristic. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

theorem actual_smooth_pos_part_eventual_exact (κ : ℕ→ℝ) (hκ : ∀ n,0<κ n) (hκL : Tendsto κ atTop (𝓝 0)) (a:ℝ) :
    ∀ᶠ n in atTop,actualSmoothPosPart (κ n) a=max a 0 ∧ actualSmoothPosPartJet (κ n) a=(if 0<a then 1 else 0) := by
  by_cases ha : 0<a
  · filter_upwards [hκL.eventually (Iio_mem_nhds ha)] with n hn
    simpa only [max_eq_left ha.le,if_pos ha] using actual_smooth_pos_part_positive_exact (κ n) a (hκ n) hn
  · exact Eventually.of_forall fun n=>by simpa only [max_eq_right (le_of_not_gt ha),if_neg ha] using actual_smooth_pos_part_zero (κ n) a (hκ n) (le_of_not_gt ha)

theorem actual_smooth_min_pair_eventual_jet (κ : ℕ→ℝ) (hκ : ∀ n,0<κ n) (hκL : Tendsto κ atTop (𝓝 0))
    (r s R S : ℝ) (hr : 0≤r) (hs : 0≤s) (hrZ : r=0→R=0) (hsZ : s=0→S=0) :
    ∀ᶠ n in atTop,actualSmoothMinPair (κ n) r s=min r s ∧
      actualSmoothPosPartJet (κ n) r*R=R ∧
      actualSmoothMinRJet (κ n) r s*R+actualSmoothMinSJet (κ n) r s*S=(if s<r then S else R) := by
  have hR := actual_smooth_pos_part_eventual_exact κ hκ hκL r
  have hS := actual_smooth_pos_part_eventual_exact κ hκ hκL s
  have hD := actual_smooth_pos_part_eventual_exact κ hκ hκL (r-s)
  filter_upwards [hR,hS,hD] with n hnR hnS hnD
  have hRj : actualSmoothPosPartJet (κ n) r*R=R := by
    rw [hnR.2]
    by_cases h : 0<r
    · simp [h]
    · simp [h,hrZ (le_antisymm (le_of_not_gt h) hr)]
  have hSj : actualSmoothPosPartJet (κ n) s*S=S := by
    rw [hnS.2]
    by_cases h : 0<s
    · simp [h]
    · simp [h,hsZ (le_antisymm (le_of_not_gt h) hs)]
  refine ⟨?_,hRj,?_⟩
  · unfold actualSmoothMinPair
    rw [hnR.1,hnS.1,max_eq_left hr,max_eq_left hs,hnD.1]
    rcases le_or_gt r s with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h,sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr h.le),min_eq_right h.le]
      ring
  · unfold actualSmoothMinRJet actualSmoothMinSJet
    rw [hnR.1,hnS.1,max_eq_left hr,max_eq_left hs,hnD.2]
    rw [mul_assoc,mul_assoc,hRj,hSj]
    by_cases h : s<r
    · simp [h,sub_pos.mpr h]
    · simp [h,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))]
#print axioms actual_smooth_pos_part_eventual_exact
#print axioms actual_smooth_min_pair_eventual_jet
end LiebFiniteSpinSewing
