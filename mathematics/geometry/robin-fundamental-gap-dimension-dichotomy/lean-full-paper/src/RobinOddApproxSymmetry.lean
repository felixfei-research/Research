import RobinOddSmoothApprox
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 700000
theorem smooth_abs_even (δ x : ℝ) : smoothAbs δ (-x)=smoothAbs δ x := by unfold smoothAbs; rw [neg_sq]
theorem smooth_pos_neg (δ x : ℝ) : smoothPos δ (-x)=smoothPos δ x-x := by
  unfold smoothPos
  rw [smooth_abs_even]
  ring
theorem smooth_odd_cut_odd (D δ x : ℝ) : smoothOddCut D δ (-x)= -smoothOddCut D δ x := by
  unfold smoothOddCut
  rw [show 8*(-x)/D+1= -(8*x/D-1) by ring,show 8*(-x)/D-1= -(8*x/D+1) by ring,smooth_pos_neg,smooth_pos_neg]
  ring
#print axioms smooth_abs_even
#print axioms smooth_pos_neg
#print axioms smooth_odd_cut_odd
end RobinFull
