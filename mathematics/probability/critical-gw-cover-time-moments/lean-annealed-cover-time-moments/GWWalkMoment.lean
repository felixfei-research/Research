import GWWalkCover

open scoped BigOperators
open Finset
noncomputable section
namespace GWCover

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tail_at_block_of_mean (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj r j (x,{x})≤M)
    (hsize : 2*M≤k) :
    ∀ x,tail adj r k (x,{x})≤(1/2 : ℝ) := by
  intro x
  have hh : (k:ℝ)*tail adj r k (x,{x})≤M := calc
    _ = ∑ j∈Finset.range k,tail adj r k (x,{x}) := by simp [nsmul_eq_mul]
    _ ≤ ∑ j∈Finset.range k,tail adj r j (x,{x}) := by
      exact Finset.sum_le_sum fun j hj =>
        tail_antitone_time adj r hd (x,{x}) (Finset.mem_range.mp hj).le
    _ ≤ _ := hM x
  have hpositive : 0<(k:ℝ) := by exact_mod_cast hk
  exact le_of_mul_le_mul_right (by linarith [hh, hsize] :
    tail adj r k (x,{x})*k≤(1/2 : ℝ)*k) hpositive

theorem tail_blocks_of_mean (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj r j (x,{x})≤M)
    (hsize : 2*M≤k) (j : ℕ) (z : WalkState V) (hz : z.1∈z.2) :
    tail adj r (j*k) z≤(1/2 : ℝ)^j :=
  tail_blocks adj r k j z hz (by norm_num) (tail_at_block_of_mean adj r hd k hk M hM hsize)

theorem endpoint_tail_bound (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj r j (x,{x})≤M)
    (hsize : 2*M≤k) (n : ℕ) (z : WalkState V) (hz : z.1∈z.2) :
    pathTail adj r n z≤(1/2 : ℝ)^(n/k) := by
  rw [←tail_eq_pathTail]
  exact (tail_antitone_time adj r hd z (Nat.div_mul_le_self n k)).trans
    (tail_blocks_of_mean adj r hd k hk M hM hsize (n/k) z hz)

/-- Probability of first completion on the (n+1)-st step. The zeroth-step mass
is handled separately; it contributes zero to every positive moment. -/
def hitAfter (adj : V→V→Bool) (r : Option V) (z : WalkState V) (n : ℕ) : ℝ :=
  pathTail adj r n z - pathTail adj r (n+1) z

theorem hitAfter_nonneg (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x, degree adj x≠0) (z : WalkState V) (n : ℕ) :
    0≤hitAfter adj r z n := by
  unfold hitAfter
  simp_rw [←tail_eq_pathTail]
  exact sub_nonneg.mpr (tail_antitone_time adj r hd z (Nat.le_succ n))

theorem hitAfter_blockSum (adj : V→V→Bool) (r : Option V) (z : WalkState V) (m k : ℕ) :
    (∑ i∈Finset.range k, hitAfter adj r z (m+i)) =
      pathTail adj r m z - pathTail adj r (m+k) z := by
  simpa only [hitAfter, Nat.add_assoc, Nat.add_zero, sub_neg_eq_add, add_comm]
    using Finset.sum_range_sub' (fun i=>pathTail adj r (m+i) z) k

def blockMoment (adj : V→V→Bool) (r : Option V) (z : WalkState V)
    (q j k : ℕ) : ℝ :=
  ∑ i∈Finset.range k, ((j*k+i+1 : ℕ):ℝ)^q * hitAfter adj r z (j*k+i)

theorem blockMoment_le (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj r j (x,{x})≤M)
    (hsize : 2*M≤k) (q j : ℕ) (z : WalkState V) (hz : z.1∈z.2) :
    blockMoment adj r z q j k ≤ (k:ℝ)^q * ((j+1:ℕ):ℝ)^q * (1/2:ℝ)^j := by
  let C : ℝ := (((j+1)*k : ℕ):ℝ)^q
  have hC : 0≤C := by positivity
  have hx : pathTail adj r (j*k) z ≤ (1/2:ℝ)^j := by
    rw [←tail_eq_pathTail]
    exact tail_blocks_of_mean adj r hd k hk M hM hsize j z hz
  have hy : 0≤ pathTail adj r (j*k+k) z := by rw [←tail_eq_pathTail]; exact tail_nonneg _ _ _ _
  unfold blockMoment
  calc
    _ ≤ ∑ i∈Finset.range k, C*hitAfter adj r z (j*k+i) := by
      refine Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right ?_ (hitAfter_nonneg adj r hd _ _)
      dsimp [C]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show j*k+i+1≤(j+1)*k from by rw [Nat.add_mul,one_mul]; have := Finset.mem_range.mp hi; omega)
    _ = C*(pathTail adj r (j*k) z - pathTail adj r (j*k+k) z) := by
      rw [←Finset.mul_sum,hitAfter_blockSum]
    _ ≤ C*(1/2:ℝ)^j := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by simp [C, mul_pow]; ring

#print axioms endpoint_tail_bound
#print axioms blockMoment_le
end GWCover
