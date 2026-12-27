import FrohlichActualClusterCoreEnergy
/-! The finite cluster trial vanishes beyond its actual summed cutoff;
the field endpoint subsequently carries no extra term. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}

theorem normalized_cluster_value_zero (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (h:F.value=0∨G.value=0):
    (actualNormalizedClusterSectorTest F G z).value=0:=by
  funext p
  change (clusterNormalization ι κ a b:ℂ)•actualClusterWave F G z p=0
  have H:actualClusterWave F G z p=0:=by
    ext s
    rw [actual_cluster_wave_apply]
    rcases h with h|h <;> simp [actualClusterLabeled,h]
  rw [H,smul_zero]

theorem cluster_partition_value_zero {k:ℕ}(F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1))(h:(F t.val).value=0∨(G (k-t.val)).value=0):
    (clusterPartitionTest F G z t).value=0:=by
  funext p
  unfold clusterPartitionTest
  rw [cluster_cast_test_apply,normalized_cluster_value_zero _ _ z h]
  rfl

theorem actual_cluster_finite_value_zero (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)(z:PhysSpace)(k:ℕ)(hk:K+L≤k):
    (actualClusterFiniteFockTest K L F G z k).value=0:=by
  funext p
  change (∑t:Fin (k+1),(clusterPartitionTest (truncatePhysicalSectorTest K F) (truncatePhysicalSectorTest L G) z t).value p)=0
  apply Finset.sum_eq_zero
  intro t _
  have H:(truncatePhysicalSectorTest K F t.val).value=0∨(truncatePhysicalSectorTest L G (k-t.val)).value=0:=by
    by_cases ht:K≤t.val
    · left;simp [truncatePhysicalSectorTest,not_lt.mpr ht,zeroPhysicalSectorTest]
    · right
      have hL:L≤k-t.val:=by omega
      simp [truncatePhysicalSectorTest,not_lt.mpr hL,zeroPhysicalSectorTest]
  rw [cluster_partition_value_zero _ _ z t H]
  rfl

theorem sector_test_ext_value {I:Type*}[Fintype I][DecidableEq I]{n:ℕ}
    (F G:PhysicalSectorTest I q n)(h:F.value=G.value):F=G:=by
  cases F;cases G;cases h;rfl

theorem actual_cluster_finite_truncate_exact (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)(z:PhysSpace)(k:ℕ):
    truncatePhysicalSectorTest (K+L) (actualClusterFiniteFockTest K L F G z) k=
      actualClusterFiniteFockTest K L F G z k:=by
  by_cases h:k<K+L
  · simp [truncatePhysicalSectorTest,h]
  · rw [truncatePhysicalSectorTest,if_neg h]
    apply sector_test_ext_value
    exact (actual_cluster_finite_value_zero K L F G z k (by omega)).symm

theorem actual_cluster_finite_field_exact_cutoff (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)(z:PhysSpace):
    actualFiniteField (K+L) (actualClusterFiniteFockTest K L F G z)=
    ∑k∈Finset.range (K+L),actualSectorFieldExpectation (actualClusterFiniteFockTest K L F G z k)
      (actualClusterFiniteFockTest K L F G z (k+1)):=by
  unfold actualFiniteField
  simp_rw [actual_cluster_finite_truncate_exact]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_finite_truncate_exact
#print axioms NeutralFrohlichFock.actual_cluster_finite_field_exact_cutoff
