import ASEP1DGapShiftVariance
import ASEP1DIntegralSquareMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def spatialPartial {α:Type*} (X:ℕ→α→ℝ) (n:ℕ) (a:α):ℝ:=∑i∈Finset.range n,X i a
def spatialMax {α:Type*} (X:ℕ→α→ℝ) (N:ℕ) (a:α):ℝ:=(Finset.range (N+1)).sup' (by simp) (fun n=>|spatialPartial X n a|)
theorem spatialPartial_absBound {α:Type*} (X:ℕ→α→ℝ) (B:ℝ) (hB:∀i a,|X i a|≤B) (n:ℕ) (a:α):
    |spatialPartial X n a|≤(n:ℝ)*B:=by
  unfold spatialPartial
  calc
    _≤∑i∈Finset.range n,|X i a|:=Finset.abs_sum_le_sum_abs _ _
    _≤_:=by simpa using Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>hB i a)
theorem spatialPartial_intervalBound {α:Type*} (X:ℕ→α→ℝ) (B:ℝ) (hB:∀i a,|X i a|≤B) (m n:ℕ) (hm:m≤n) (a:α):
    |spatialPartial X n a-spatialPartial X m a|≤((n-m:ℕ):ℝ)*B:=by
  have H:=Finset.sum_range_add (fun i=>X i a) m (n-m)
  rw [Nat.add_sub_of_le hm] at H
  unfold spatialPartial
  rw [H,add_sub_cancel_left]
  calc
    _≤∑i∈Finset.range (n-m),|X (m+i) a|:=Finset.abs_sum_le_sum_abs _ _
    _≤_:=by simpa using Finset.sum_le_sum (s:=Finset.range (n-m)) (fun i hi=>hB (m+i) a)
theorem spatialMax_gridBound {α:Type*} (X:ℕ→α→ℝ) (B:ℝ) (hB:∀i a,|X i a|≤B) (hB0:0≤B)
    (N K:ℕ) (hK:0<K) (a:α):
    spatialMax X N a≤(∑k∈Finset.range (K+1),|spatialPartial X (k*(N/K+1)) a|)+((N/K+1:ℕ):ℝ)*B:=by
  let m:=N/K+1
  have hm:0<m:=by simp [m]
  unfold spatialMax
  apply Finset.sup'_le
  intro n hn
  have hnN:n≤N:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  let k:=n/m
  have hkN:k≤K:=by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hm).2
    have H:=Nat.mod_lt N hK
    have H2:=Nat.mod_add_div N K
    have H3:K*(N/K+1)>N:=by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have H4:(K+1)*m>N:=lt_of_lt_of_le H3 (Nat.mul_le_mul_right m (Nat.le_succ K))
    exact hnN.trans_lt H4
  have hkm:k*m≤n:=by simpa [k,Nat.mul_comm] using Nat.div_mul_le_self n m
  have hrem:n-k*m<m:=by
    have H:=Nat.mod_add_div n m
    have H2:=Nat.mod_lt n hm
    rw [Nat.mul_comm] at H
    dsimp [k]
    omega
  have hD:=spatialPartial_intervalBound X B hB (k*m) n hkm a
  have hD':|spatialPartial X n a-spatialPartial X (k*m) a|≤(m:ℝ)*B:=hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrem.le) hB0)
  have hS:|spatialPartial X (k*m) a|≤∑l∈Finset.range (K+1),|spatialPartial X (l*m) a|:=
    Finset.single_le_sum (f:=fun l=>|spatialPartial X (l*m) a|) (fun l hl=>abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkN))
  calc
    _≤|spatialPartial X n a-spatialPartial X (k*m) a|+|spatialPartial X (k*m) a|:=by
      convert abs_add_le (spatialPartial X n a-spatialPartial X (k*m) a) (spatialPartial X (k*m) a) using 1 <;> ring_nf
    _≤_:=by dsimp [m] at hD' hS ⊢; linarith
#print axioms spatialPartial_absBound
#print axioms spatialPartial_intervalBound
#print axioms spatialMax_gridBound
end
end ASEP1D
