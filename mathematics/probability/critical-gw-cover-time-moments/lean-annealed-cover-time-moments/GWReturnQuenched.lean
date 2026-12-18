import GWReturnStep

open scoped BigOperators ENNReal
open Finset
noncomputable section
namespace GWCover

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem blockMoment_of_block_le (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hc : ∀ x,tail adj r k (x,{x})≤(1/2:ℝ))
    (q j : ℕ) (z : WalkState V) (hz : z.1∈z.2) :
    blockMoment adj r z q j k ≤ (k:ℝ)^q * ((j+1:ℕ):ℝ)^q * (1/2:ℝ)^j := by
  let C : ℝ := (((j+1)*k : ℕ):ℝ)^q
  have hC : 0≤C := by positivity
  have hx : pathTail adj r (j*k) z ≤ (1/2:ℝ)^j := by
    rw [←tail_eq_pathTail]
    exact tail_blocks adj r k j z hz (by norm_num) hc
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

theorem quenched_moment_of_block (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k)
    (hc : ∀ x,tail adj r k (x,{x})≤(1/2:ℝ)) (q : ℕ) (z : WalkState V) (hz : z.1∈z.2) :
    Summable (fun n : ℕ=>((n+1:ℕ):ℝ)^q * hitAfter adj r z n) ∧
      (∑' n : ℕ, ((n+1:ℕ):ℝ)^q * hitAfter adj r z n) ≤ (k:ℝ)^q * momentConstant q := by
  letI : NeZero k := ⟨hk.ne'⟩
  let F : ℕ→ℝ := fun n=>((n+1:ℕ):ℝ)^q * hitAfter adj r z n
  have hF (n : ℕ) : 0≤F n := mul_nonneg (by positivity) (hitAfter_nonneg adj r hd z n)
  let G : ℕ×Fin k → ℝ := fun w=> F (w.1*k+w.2)
  have hG : 0≤G := fun w=>hF _
  have hblock (j : ℕ) : (∑' i : Fin k,G (j,i)) = blockMoment adj r z q j k := by
    rw [tsum_fintype,blockMoment,←Fin.sum_univ_eq_sum_range]
  let B : ℕ→ℝ := fun j=>(k:ℝ)^q*((j+1:ℕ):ℝ)^q*(1/2:ℝ)^j
  have hB : Summable B := by
    simpa only [B,mul_assoc] using (summable_momentConstant q).mul_left ((k:ℝ)^q)
  have hGM (j : ℕ) : (∑' i : Fin k,G (j,i))≤B j := by
    rw [hblock]
    exact blockMoment_of_block_le adj r hd k hc q j z hz
  have hGS : Summable G := (summable_prod_of_nonneg hG).mpr ⟨
    fun _=>(hasSum_fintype _).summable, Summable.of_nonneg_of_le
      (fun j=>tsum_nonneg fun i=>hG (j,i)) hGM hB⟩
  have hS : Summable F := (Nat.divModEquiv k).symm.summable_iff.mp hGS
  refine ⟨hS,?_⟩
  change (∑' n,F n) ≤ _
  rw [←(Nat.divModEquiv k).symm.tsum_eq F]
  change (∑' w,G w) ≤ _
  rw [hGS.tsum_prod]
  have hw := (Summable.of_nonneg_of_le
      (fun j=>tsum_nonneg fun i=>hG (j,i)) hGM hB).tsum_le_tsum hGM hB
  change _ ≤ _
  refine hw.trans_eq ?_
  simp only [B,mul_assoc,tsum_mul_left,momentConstant]

#print axioms quenched_moment_of_block
end GWCover
