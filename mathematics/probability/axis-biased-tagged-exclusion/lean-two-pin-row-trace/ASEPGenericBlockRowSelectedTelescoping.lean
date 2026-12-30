import ASEPGenericFiniteL1Limit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepBlockRowSelectedTelescoping {E I:Type*} [AddCommGroup E] (b N:ℕ) (hN:0<N)
    (sel:ℕ→I) (F:I→ℕ→E):
    (∑j∈Finset.range (b*N),(F (sel (j/N)) (j+1)-F (sel (j/N)) j))=
      ∑i∈Finset.range b,(F (sel i) ((i+1)*N)-F (sel i) (i*N)):=by
  rw [asepSumRangeBlocks]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _=∑r∈Finset.range N,(F (sel i) (i*N+r+1)-F (sel i) (i*N+r)):=Finset.sum_congr rfl fun r hr=>by rw [asepNatBlockDiv N i r hN (Finset.mem_range.mp hr)]
    _=_:=by rw [asepBlockRowTelescoping];simp [Nat.succ_mul]

theorem asepBlockRowSelectedScaledTelescoping {I:Type*} (b N:ℕ) (hN:0<N)
    (sel:ℕ→I) (F:I→ℕ→ℝ) (s:ℝ):
    (∑j∈Finset.range (b*N),s*(F (sel (j/N)) (j+1)-F (sel (j/N)) j))=
      s*(∑i∈Finset.range b,(F (sel i) ((i+1)*N)-F (sel i) (i*N))):=by
  rw [Finset.mul_sum]
  simpa only [←Finset.mul_sum] using congrArg (fun z:ℝ=>s*z) (asepBlockRowSelectedTelescoping b N hN sel F)

#print axioms asepBlockRowSelectedTelescoping
#print axioms asepBlockRowSelectedScaledTelescoping
end
end ASEPTwoPin
