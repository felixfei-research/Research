import ASEP1DLabPiecewiseResidual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labPieceBound (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (C:ℕ→ℝ) (τ:ℕ→NNReal) (n:ℕ):ℝ:=
  ∑i∈Finset.range n,(2*C i+((∑z∈S,p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((τ (i+1):ℝ)-(τ i:ℝ)))
theorem labPieceForward_absBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:0≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal) (a:LabTrajectory):
    |labPieceForward S p R L F τ n t a|≤labPieceBound S p R L C τ n:=by
  unfold labPieceForward labPieceBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  let v:=labTimeClip (τ i) (τ (i+1)) t
  have hv:=labTimeClip_bounds (τ i) (τ (i+1)) (hτ (Nat.le_succ i)) t
  have H:=labForwardResidual_bound S p hp (τ i) v hv.1 (R i) L (hR i) hL (F i) (C i) (hC i) a
  have hc:0≤C i:=(abs_nonneg _).trans (hC i default)
  have hp0:0≤∑z∈S,p z:=Finset.sum_nonneg fun z _=>hp z
  have hR0:0≤((R i+L:ℤ):ℝ):=by exact_mod_cast add_nonneg (hR i) hL
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right (NNReal.coe_le_coe.mpr hv.2) _) (by positivity)) _)
theorem labPieceBackward_absBound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:0≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (t:NNReal) (a:LabTrajectory):
    |labPieceBackward S p R L F τ n t a|≤labPieceBound S (reversedLineRate p) R L C τ n:=by
  unfold labPieceBackward labPieceBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  let v:=labTimeClip (τ i) (τ (i+1)) t
  have hv:=labTimeClip_bounds (τ i) (τ (i+1)) (hτ (Nat.le_succ i)) t
  have H:=labBackwardResidual_bound S p hp v (τ (i+1)) hv.2 (R i) L (hR i) hL (F i) (C i) (hC i) a
  have hc:0≤C i:=(abs_nonneg _).trans (hC i default)
  have hp0:0≤∑z∈S,reversedLineRate p z:=Finset.sum_nonneg fun z _=>hp (-z)
  have hR0:0≤((R i+L:ℤ):ℝ):=by exact_mod_cast add_nonneg (hR i) hL
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (NNReal.coe_le_coe.mpr hv.1) _) (by positivity)) _)
theorem labPieceForward_terminal (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (a:LabTrajectory):
    labPieceForward S p R L F τ n (τ n) a=∑i∈Finset.range n,labForwardResidual S p (R i) L (F i) (τ i) (τ (i+1)) a:=by
  unfold labPieceForward
  apply Finset.sum_congr rfl
  intro i hi
  rw [labTimeClip_above _ _ _ (hτ (Nat.le_succ i)) (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))]
theorem labPieceBackward_terminal (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (a:LabTrajectory):
    labPieceBackward S p R L F τ n (τ 0) a=∑i∈Finset.range n,labBackwardResidual S p (R i) L (F i) (τ i) (τ (i+1)) a:=by
  unfold labPieceBackward
  apply Finset.sum_congr rfl
  intro i hi
  rw [labTimeClip_below _ _ _ (hτ (Nat.zero_le i))]
#print axioms labPieceForward_absBound
#print axioms labPieceBackward_absBound
#print axioms labPieceForward_terminal
#print axioms labPieceBackward_terminal
end
end ASEP1D
