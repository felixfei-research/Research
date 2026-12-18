import GWWalkMoment
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators
open Finset
noncomputable section
namespace GWCover

variable {V : Type*} [Fintype V] [DecidableEq V]

def momentConstant (q : ℕ) : ℝ := ∑' j : ℕ, ((j+1 : ℕ):ℝ)^q*(1/2:ℝ)^j

theorem summable_momentConstant (q : ℕ) :
    Summable (fun j : ℕ => ((j+1 : ℕ):ℝ)^q*(1/2:ℝ)^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) q (r:=(1/2:ℝ)) (by norm_num)
  have hs := (summable_nat_add_iff 1).mpr h
  have hs' := hs.mul_left (2:ℝ)
  convert hs' using 1
  funext j
  rw [pow_succ]
  ring

theorem quenched_first_completion_moment (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (k : ℕ) (hk : 0<k) (M : ℝ)
    (hM : ∀ x, ∑ j∈Finset.range k, tail adj r j (x,{x})≤M)
    (hsize : 2*M≤k) (q : ℕ) (z : WalkState V) (hz : z.1∈z.2) :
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
    exact blockMoment_le adj r hd k hk M hM hsize q j z hz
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

#print axioms quenched_first_completion_moment
end GWCover
