import ASEPFiniteRangeFiniteBalancedSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeFiniteBalancedEnergy {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (f:ι→ℝ):ℝ:=
  ∑i,∑j,q i j*(f j-f i)^2

theorem asepFiniteRangeFiniteBalancedEnergyNonneg {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (hq:∀i j,0≤q i j) (f:ι→ℝ):
    0≤asepFiniteRangeFiniteBalancedEnergy q f:=by
  unfold asepFiniteRangeFiniteBalancedEnergy
  apply Finset.sum_nonneg;intro i _
  apply Finset.sum_nonneg;intro j _
  exact mul_nonneg (hq i j) (sq_nonneg _)

theorem asepFiniteRangeFiniteBalancedGradientEnergy {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (hq:∀i j,0≤q i j) (f:ι→ℝ):
    ‖asepFiniteRangeFiniteBalancedGradient q f‖≤Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q f):=by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro e
  apply (Real.le_sqrt (norm_nonneg _) (asepFiniteRangeFiniteBalancedEnergyNonneg q hq f)).mpr
  change |Real.sqrt (q e.1 e.2)*(f e.2-f e.1)|^2≤_
  rw [sq_abs,mul_pow,Real.sq_sqrt (hq _ _)]
  unfold asepFiniteRangeFiniteBalancedEnergy
  exact (Finset.single_le_sum (fun j _=>mul_nonneg (hq e.1 j) (sq_nonneg (f j-f e.1))) (Finset.mem_univ e.2)).trans
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg fun j _=>mul_nonneg (hq i j) (sq_nonneg (f j-f i))) (Finset.mem_univ e.1))

theorem asepFiniteRangeFiniteBalancedEnergySector {ι:Type*} [Fintype ι] (q:ι→ι→ℝ)
    (hq:∀i j,0≤q i j) (hbalance:∀i,(∑j,q i j)=(∑j,q j i)):
    ∃C:ℝ,0≤C∧∀f g,|∑i,∑j,q i j*f i*(g j-g i)|≤
      C*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q f)*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q g):=by
  obtain ⟨C,hC,hB⟩:=asepFiniteRangeFiniteBalancedSector q hq hbalance
  refine ⟨C,hC,fun f g=>(hB f g).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (asepFiniteRangeFiniteBalancedGradientEnergy q hq f) hC)
    (asepFiniteRangeFiniteBalancedGradientEnergy q hq g) (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))

#print axioms asepFiniteRangeFiniteBalancedEnergy
#print axioms asepFiniteRangeFiniteBalancedGradientEnergy
#print axioms asepFiniteRangeFiniteBalancedEnergySector
end
end ASEPTwoPin
