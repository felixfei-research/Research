import ASEP1DHeightBoxArrowAlignment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightBoxDerivativeWeight (N:ℕ) (y:ℝ) (k:ℤ):ℝ:=
  if ⌊y⌋<k ∧ k≤⌊y⌋+(N:ℤ) then 1/N else 0
theorem heightBoxDerivative_errorSupport (N:ℕ) (hN:0<N) (y:ℝ) (k:ℤ)
    (h0:k≠⌊y⌋) (h1:k≠⌊y⌋+(N:ℤ)):
    heightBoxWeight N y k=heightBoxDerivativeWeight N y k := by
  unfold heightBoxDerivativeWeight
  split_ifs with h
  · exact heightBoxWeight_inside N y k h.1 (by omega)
  · apply heightBoxWeight_support
    simp only [Finset.mem_Icc,not_and_or,not_le] at *
    omega
theorem heightBoxDerivative_differenceMass (N:ℕ) (hN:0<N) (y:ℝ) (D:Finset ℤ):
    ∑k∈D,|heightBoxWeight N y k-heightBoxDerivativeWeight N y k|≤2/(N:ℝ) := by
  let I:Finset ℤ:={⌊y⌋,⌊y⌋+(N:ℤ)}
  let U:=D∪I
  let f:=fun k=>|heightBoxWeight N y k-heightBoxDerivativeWeight N y k|
  have hD : ∑k∈D,f k≤∑k∈U,f k:=Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>abs_nonneg _)
  have hI : ∑k∈I,f k=∑k∈U,f k:=by
    apply Finset.sum_subset Finset.subset_union_right
    intro k hk hki
    have hh: k≠⌊y⌋ ∧ k≠⌊y⌋+(N:ℤ):=by simpa [I] using hki
    simp [f,heightBoxDerivative_errorSupport N hN y k hh.1 hh.2]
  rw [←hI] at hD
  change ∑k∈D,f k≤2/(N:ℝ)
  apply hD.trans
  have hm:⌊y⌋∉({⌊y⌋+(N:ℤ)}:Finset ℤ):=by simp;omega
  change ∑k∈insert ⌊y⌋ ({⌊y⌋+(N:ℤ)}:Finset ℤ), f k≤_
  rw [Finset.sum_insert hm,Finset.sum_singleton]
  have hb(k:ℤ):f k≤1/(N:ℝ):=by
    dsimp [f]
    rw [abs_le]
    have h0:=heightBoxWeight_nonneg N y k
    have h1:=heightBoxWeight_le N y k
    have h2:0≤heightBoxDerivativeWeight N y k:=by unfold heightBoxDerivativeWeight;split_ifs <;> positivity
    have h3:heightBoxDerivativeWeight N y k≤1/(N:ℝ):=by unfold heightBoxDerivativeWeight;split_ifs <;> first | rfl | positivity
    constructor <;> linarith
  have h:=add_le_add (hb ⌊y⌋) (hb (⌊y⌋+(N:ℤ)))
  convert h using 1 <;> ring
#print axioms heightBoxDerivative_errorSupport
#print axioms heightBoxDerivative_differenceMass
end
end ASEP1D
