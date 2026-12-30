import ASEPFiniteRangeMarkedPiecewiseCharacteristicRow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepSumRangeBlocks {E:Type*} [AddCommMonoid E] (f:ℕ→E) (b N:ℕ):
    (∑j∈Finset.range (b*N),f j)=∑i∈Finset.range b,∑r∈Finset.range N,f (i*N+r):=by
  induction b with
  | zero=>simp
  | succ b ih=>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

def asepBlockRowTime (N:ℕ) (w:ℕ→NNReal) (j:ℕ):NNReal:=
  ∑l∈Finset.range j,w (l/N)

theorem asepBlockRowTimeMono (N:ℕ) (w:ℕ→NNReal):Monotone (asepBlockRowTime N w):=by
  intro i j hij
  unfold asepBlockRowTime
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

theorem asepBlockRowTimeUnit (N:ℕ) (w:ℕ→NNReal) (hw:∀i,w i≤1) (j:ℕ):
    asepBlockRowTime N w (j+1)-asepBlockRowTime N w j≤1:=by
  unfold asepBlockRowTime
  rw [Finset.sum_range_succ,add_tsub_cancel_left]
  exact hw _

theorem asepNatBlockDiv (N i r:ℕ) (hN:0<N) (hr:r<N):(i*N+r)/N=i:=by
  rw [Nat.mul_comm i N,Nat.mul_add_div hN,Nat.div_eq_of_lt hr,add_zero]

theorem asepBlockRowTimeBoundary (N:ℕ) (hN:0<N) (w:ℕ→NNReal) (i:ℕ):
    asepBlockRowTime N w (i*N)=(N:NNReal)*(∑j∈Finset.range i,w j):=by
  unfold asepBlockRowTime
  rw [asepSumRangeBlocks,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _=∑r∈Finset.range N,w j:=Finset.sum_congr rfl fun r hr=>by rw [asepNatBlockDiv N j r hN (Finset.mem_range.mp hr)]
    _=_:=by simp [nsmul_eq_mul]

theorem asepBlockRowTelescoping {E:Type*} [AddCommGroup E] (N i:ℕ) (F:ℕ→E):
    (∑r∈Finset.range N,(F (i+r+1)-F (i+r)))=F (i+N)-F i:=by
  induction N with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih];simp only [Nat.add_succ];abel

#print axioms asepSumRangeBlocks
#print axioms asepBlockRowTimeMono
#print axioms asepBlockRowTimeUnit
#print axioms asepNatBlockDiv
#print axioms asepBlockRowTimeBoundary
#print axioms asepBlockRowTelescoping
end
end ASEPTwoPin
