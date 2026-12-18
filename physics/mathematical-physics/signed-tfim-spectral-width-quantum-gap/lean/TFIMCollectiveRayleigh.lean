import TFIMCollectiveDicke
import TFIMSqueezedCutoff

namespace SignedTFIM
open scoped BigOperators
open Filter
open scoped Topology
noncomputable def spinDickeTrial (N : ℕ) (f : ℕ → ℝ) (K : ℕ) (τ : Fin N → Bool) :=
  ∑ k ∈ Finset.range (K+1), f k * spinDicke N k τ

theorem spinDickeTrial_norm (N K : ℕ) (hK : K ≤ N) (f : ℕ → ℝ) :
    collectiveDot (spinDickeTrial N f K) (spinDickeTrial N f K) =
      ∑ k ∈ Finset.range (K+1), (f k)^2 := by
  unfold collectiveDot spinDickeTrial
  have h (τ : Fin N → Bool) :
      (∑ k ∈ Finset.range (K+1), f k * spinDicke N k τ) *
        (∑ l ∈ Finset.range (K+1), f l * spinDicke N l τ) =
      ∑ k ∈ Finset.range (K+1), ∑ l ∈ Finset.range (K+1),
        (f k * f l) * (spinDicke N k τ * spinDicke N l τ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => mul_mul_mul_comm ..)
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hkn : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hK
  change (∑ l ∈ Finset.range (K+1), (f k * f l) *
    collectiveDot (spinDicke N k) (spinDicke N l)) = _
  simp_rw [spinDicke_orthonormal N k _ hkn, hkn, true_and]
  simp_rw [show ∀ l, (f k*f l)*(if k=l then (1:ℝ) else 0) =
      if l=k then (f k)^2 else 0 by
    intro l
    by_cases h : l=k
    · subst l; simp [pow_two]
    · simp only [if_neg h,if_neg (Ne.symm h),mul_zero]]
  simp [hk]

theorem collectiveRelativeEnergy_walsh (N : ℕ) (η w : ℝ) (v : (Fin N → Bool) → ℝ) :
    collectiveRelativeEnergy η w (spinWalshTransform v) =
      η*((N:ℝ)- collectiveDot (fun τ => ((N:ℝ)-2*(excitationLayer τ:ℝ))*v τ) v) -
       w/(2*(N:ℝ))*collectiveDot (collectSites pauliXReal v) (collectSites pauliXReal v) := by
  unfold collectiveRelativeEnergy
  rw [spinWalshTransform_collectiveX_layer,spinWalshTransform_collectiveZ_flip,
    spinWalshTransform_isometry,spinWalshTransform_isometry,Fintype.card_fin]

#print axioms spinDickeTrial_norm
#print axioms collectiveRelativeEnergy_walsh
end SignedTFIM
