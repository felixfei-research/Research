import FrohlichActualClusterFieldOccupation
/-! The two selected occupation pairs are the previously verified
normalized physical adjacent-sector pairings, with exact Fin casts. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b k:ℕ}
local instance :InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

theorem cluster_cast_test_apply {n k:ℕ}(e:n=k)(F:PhysicalSectorTest (ι⊕κ) q n)(p:PhysicalJointSpace (ι⊕κ) k):
    (clusterCastTest e F).value p=F.value (p.1,p.2∘finCongr e):=by
  subst k
  rfl

theorem cluster_cast_test_heq {n k:ℕ}(e:n=k)(F:PhysicalSectorTest (ι⊕κ) q n):
    HEq (clusterCastTest e F) F:=by subst k;rfl

theorem cluster_partition_canonical (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(a b:ℕ):
    clusterPartitionTest (k:=a+b) F G z ⟨a,by omega⟩=
      actualNormalizedClusterSectorTest (F a) (G b) z:=by
  unfold clusterPartitionTest
  apply eq_of_heq
  apply HEq.trans (cluster_cast_test_heq _ _)
  have H(c d:ℕ)(h:c=d):HEq (actualNormalizedClusterSectorTest (F a) (G c) z)
      (actualNormalizedClusterSectorTest (F a) (G d) z):=by subst d;rfl
  exact H _ _ (by change a+b-a=b;omega)

theorem cluster_partition_cast (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(a b k:ℕ)(e:a+b=k):
    clusterPartitionTest (k:=k) F G z ⟨a,by omega⟩=
      clusterCastTest e (actualNormalizedClusterSectorTest (F a) (G b) z):=by
  subst k
  exact cluster_partition_canonical F G z a b

theorem cluster_occupation_left_canonical (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(a b:ℕ)(p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace):
    clusterOccupationPair F G z (⟨a,by omega⟩:Fin (a+b+1))
      (⟨a+1,by omega⟩:Fin (a+b+2)) p y=
    inner ℝ ((actualNormalizedClusterSectorTest (F a) (G b) z).value p)
      ((actualNormalizedClusterSectorTest (F (a+1)) (G b) z).value (clusterLeftInsertPoint p y)):=by
  unfold clusterOccupationPair
  rw [cluster_partition_canonical,
    cluster_partition_cast F G z (a+1) b (a+b+1) (by omega),
    cluster_cast_test_apply]
  rfl

theorem cluster_occupation_right_canonical (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(a b:ℕ)(p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace):
    clusterOccupationPair F G z (⟨a,by omega⟩:Fin (a+b+1))
      (⟨a,by omega⟩:Fin (a+b+2)) p y=
    inner ℝ ((actualNormalizedClusterSectorTest (F a) (G b) z).value p)
      ((actualNormalizedClusterSectorTest (F a) (G (b+1)) z).value (clusterRightInsertPoint p y)):=by
  unfold clusterOccupationPair
  rw [cluster_partition_canonical,
    cluster_partition_cast F G z a (b+1) (a+b+1) (by omega),
    cluster_cast_test_apply]
  rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_occupation_left_canonical
#print axioms NeutralFrohlichFock.cluster_occupation_right_canonical
