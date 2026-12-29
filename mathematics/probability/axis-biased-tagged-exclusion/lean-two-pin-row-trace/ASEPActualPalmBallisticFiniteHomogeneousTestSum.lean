import ASEPActualPalmBallisticFlatPreservePolynomialGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualFiniteHomogeneousTestSum (D:Finset ℕ) (H:ℕ→GlobalCloudL2):GlobalCloudL2:=∑k∈D,H k

theorem actualFiniteHomogeneousTestSumDegree (D:Finset ℕ) (H:ℕ→GlobalCloudL2)
    (hH:∀k B,B.card≠k+1→H k B=0) (n:ℕ):
    actualCloudDegreeLpRestriction (actualFiniteHomogeneousTestSum D H) n=
      if n∈D.image Nat.succ then H (n-1) else 0:=by
  apply Subtype.ext
  funext B
  change actualCloudDegreeRestriction (actualFiniteHomogeneousTestSum D H) n B=_
  have hsum:actualFiniteHomogeneousTestSum D H B=∑k∈D,H k B:=by
    change actualPalmL2CoeffEval B (∑k∈D,H k)=_
    rw [map_sum];rfl
  unfold actualCloudDegreeRestriction
  by_cases hn:n∈D.image Nat.succ
  · obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hn
    rw [if_pos hn]
    split_ifs with hb
    · rw [hsum]
      apply Finset.sum_eq_single k
      · intro j hj hjk
        exact hH j B (by omega)
      · exact fun h=>False.elim (h hk)
    · exact (hH k B hb).symm
  · rw [if_neg hn]
    split_ifs with hb
    · rw [hsum]
      apply Finset.sum_eq_zero
      intro k hk
      exact hH k B (fun he=>hn (Finset.mem_image.mpr ⟨k,hk,by omega⟩))
    · rfl

theorem actualFiniteHomogeneousTestSumDegreeAtMost (D:Finset ℕ) (H:ℕ→GlobalCloudL2)
    (hH:∀k B,B.card≠k+1→H k B=0) (m:ℕ) (hm:∀k∈D,k+1≤m):
    actualDegreeAtMost m (actualFiniteHomogeneousTestSum D H):=by
  intro B hB
  have hsum:actualFiniteHomogeneousTestSum D H B=∑k∈D,H k B:=by
    change actualPalmL2CoeffEval B (∑k∈D,H k)=_
    rw [map_sum];rfl
  rw [hsum]
  exact Finset.sum_eq_zero (fun k hk=>hH k B (by have :=hm k hk;omega))

theorem actualFiniteHomogeneousTestSumMass (D:Finset ℕ) (H:ℕ→GlobalCloudL2)
    (hH:∀k B,B.card≠k+1→H k B=0):
    ENNReal.ofReal (‖actualFiniteHomogeneousTestSum D H‖^2)=
      ∑k∈D,ENNReal.ofReal (‖H k‖^2):=by
  rw [←actualCloudDegreeMassSum]
  simp_rw [actualFiniteHomogeneousTestSumDegree D H hH]
  rw [tsum_eq_sum (s:=D.image Nat.succ)]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [hk,Finset.mem_image]
    · exact fun _ _ _ _ h=>Nat.succ_injective h
  · intro n hn
    simp [hn]

theorem actualFiniteHomogeneousTestSumReference (D:Finset ℕ) (H:ℕ→GlobalCloudL2)
    (hH:∀k B,B.card≠k+1→H k B=0):
    (∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n
      (actualCloudDegreeRestriction (actualFiniteHomogeneousTestSum D H) n))=
      ∑k∈D,((k+2:ℕ):ℝ≥0∞)*complexExchangeEnergy (k+1) (H k):=by
  change (∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n
      (actualCloudDegreeLpRestriction (actualFiniteHomogeneousTestSum D H) n))=_
  simp_rw [actualFiniteHomogeneousTestSumDegree D H hH]
  rw [tsum_eq_sum (s:=D.image Nat.succ)]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      simp only [show k.succ ∈D.image Nat.succ from Finset.mem_image.mpr ⟨k,hk,rfl⟩,if_pos,Nat.succ_sub_one]
    · exact fun _ _ _ _ h=>Nat.succ_injective h
  · intro n hn
    rw [if_neg hn]
    have hz:complexExchangeEnergy n (0:GlobalCloudL2)=0:=by
      unfold complexExchangeEnergy; simp
    rw [hz,mul_zero]

#print axioms actualFiniteHomogeneousTestSumDegree
#print axioms actualFiniteHomogeneousTestSumDegreeAtMost
#print axioms actualFiniteHomogeneousTestSumMass
#print axioms actualFiniteHomogeneousTestSumReference
end
end ASEPTwoPin
