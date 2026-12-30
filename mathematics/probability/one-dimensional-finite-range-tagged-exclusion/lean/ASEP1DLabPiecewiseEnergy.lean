import ASEP1DGenericOrthogonalFiniteSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1700000
def labPieceEnergy (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ)
    (F:ℕ→(ℤ→Bool)→ℝ) (τ:ℕ→NNReal) (n:ℕ):ℝ:=
  ∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))*(∫η,labArrowSquare S p (R i) L (F i) η∂palmMeasure ρ hρ hρ1)
theorem labPieceForward_energy (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    (∫a,(labPieceForward S p R L F τ n (τ n) a)^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤labPieceEnergy S ρ hρ hρ1 p R L F τ n:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let X:=fun i=>labForwardResidual S p (R i) L (F i) (τ i) (τ (i+1))
  let B:=fun i=>2*C i+((∑z∈S,p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((τ (i+1):ℝ)-(τ i:ℝ))
  have hXp(i:ℕ):@Measurable _ _ (labPast (τ (i+1))) _ (X i):=labForwardResidual_past S p (R i) L (F i) (hM i) _ _ (hτ (Nat.le_succ i))
  have hXb(i:ℕ):∀a,|X i a|≤B i:=labForwardResidual_bound S p hp _ _ (hτ (Nat.le_succ i)) _ L (hR i) (by omega) _ _ (hC i)
  have hB0(i:ℕ):0≤B i:=(abs_nonneg _).trans (hXb i default)
  have hLp(i:ℕ):MemLp (X i) 2 μ:=MemLp.of_bound ((hXp i).mono (labPast_le _) le_rfl).stronglyMeasurable.aestronglyMeasurable (B i) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hXb i a)
  have hcross(i j:ℕ)(hij:i<j)(hj:j<n):(∫a,X i a*X j a∂μ)=0:=by
    have hpi:@Measurable _ _ (labPast (τ j)) _ (X i):=(hXp i).mono (labPast_mono (hτ (by omega : i+1≤j))) le_rfl
    exact labForwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos (R j) L (hR j) hL hZ (F j) (hF j) (hM j) (C j) (hC j) (τ j) (τ (j+1)) (hτ (Nat.le_succ j)) (X i) hpi (B i) (hB0 i) (hXb i)
  simp_rw [labPieceForward_terminal S p R L F τ hτ n]
  change (∫a,(∑i∈Finset.range n,X i a)^2∂μ)≤_
  rw [orthogonalFiniteSum_square μ n X hLp hcross]
  unfold labPieceEnergy
  exact Finset.sum_le_sum fun i hi=>(labResidual_energyBoth S hS hSym ρ hρ hρ1 p hp hpos (R i) L (hR i) hL hZ (F i) (hF i) (hM i) (C i) (hC i) (τ i) (τ (i+1)) (hτ (Nat.le_succ i))).1
theorem labPieceBackward_energy (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    (∫a,(labPieceBackward S p R L F τ n (τ 0) a)^2∂labMixtureLaw S ρ hρ hρ1 p hp)≤labPieceEnergy S ρ hρ hρ1 p R L F τ n:=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let X:=fun i=>labBackwardResidual S p (R i) L (F i) (τ i) (τ (i+1))
  let B:=fun i=>2*C i+((∑z∈S,reversedLineRate p z)*(2*((R i+L:ℤ):ℝ)+1)*(2*C i))*((τ (i+1):ℝ)-(τ i:ℝ))
  have hXp(i:ℕ):@Measurable _ _ (labFuture (τ i)) _ (X i):=labBackwardResidual_future S p (R i) L (F i) (hM i) _ _ (hτ (Nat.le_succ i))
  have hXb(i:ℕ):∀a,|X i a|≤B i:=labBackwardResidual_bound S p hp _ _ (hτ (Nat.le_succ i)) _ L (hR i) (by omega) _ _ (hC i)
  have hB0(i:ℕ):0≤B i:=(abs_nonneg _).trans (hXb i default)
  have hLp(i:ℕ):MemLp (X i) 2 μ:=MemLp.of_bound ((hXp i).mono (labFuture_le _) le_rfl).stronglyMeasurable.aestronglyMeasurable (B i) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hXb i a)
  have hcross(i j:ℕ)(hij:i<j)(hj:j<n):(∫a,X i a*X j a∂μ)=0:=by
    have hpi:@Measurable _ _ (labFuture (τ (i+1))) _ (X j):=(hXp j).mono (labFuture_anti (hτ (by omega : i+1≤j))) le_rfl
    have H:=labBackwardResidual_weightZero S hS hSym ρ hρ hρ1 p hp hpos (R i) L (hR i) hL hZ (F i) (hF i) (hM i) (C i) (hC i) (τ i) (τ (i+1)) (hτ (Nat.le_succ i)) (X j) hpi (B j) (hB0 j) (hXb j)
    simpa only [mul_comm] using H
  simp_rw [labPieceBackward_terminal S p R L F τ hτ n]
  change (∫a,(∑i∈Finset.range n,X i a)^2∂μ)≤_
  rw [orthogonalFiniteSum_square μ n X hLp hcross]
  unfold labPieceEnergy
  exact Finset.sum_le_sum fun i hi=>(labResidual_energyBoth S hS hSym ρ hρ hρ1 p hp hpos (R i) L (hR i) hL hZ (F i) (hF i) (hM i) (C i) (hC i) (τ i) (τ (i+1)) (hτ (Nat.le_succ i))).2
#print axioms labPieceForward_energy
#print axioms labPieceBackward_energy
end
end ASEP1D
