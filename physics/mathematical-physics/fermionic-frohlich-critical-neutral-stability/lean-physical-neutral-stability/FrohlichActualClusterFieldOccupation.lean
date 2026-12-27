import FrohlichActualClusterAdjacentFieldDecay
/-! The genuine finite occupation field pairs only connect the two
possible adjacent occupations. This holds pointwise for the compact
physical cluster sector, before any field integrations. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q k:ℕ}
local instance :InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

def clusterOccupationPair (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1))(u:Fin (k+2))(p:PhysicalJointSpace (ι⊕κ) k)(y:PhysSpace):ℝ:=
  inner ℝ ((clusterPartitionTest F G z t).value p)
    ((clusterPartitionTest F G z u).value (p.1,Fin.cons y p.2))

theorem cluster_cons_occupancy (R:ℝ)(t:Sector k)(y:PhysSpace):
    clusterOccupancy R (Fin.cons y t)=clusterOccupancy R t+(if ‖y‖≤R then 1 else 0):=by
  simpa using cluster_insert_occupancy (Equiv.refl (Fin (k+1))) t y R

theorem cluster_occupation_pair_nonzero (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (t:Fin (k+1))(u:Fin (k+2))(p:PhysicalJointSpace (ι⊕κ) k)(y:PhysSpace)
    (h:clusterOccupationPair F G z t u p y≠0):
    u.val=t.val+(if ‖y‖≤R then 1 else 0):=by
  have h1:(clusterPartitionTest F G z t).value p≠0:=by
    intro hz;apply h;simp [clusterOccupationPair,hz]
  have h2:(clusterPartitionTest F G z u).value (p.1,Fin.cons y p.2)≠0:=by
    intro hz;apply h;simp [clusterOccupationPair,hz]
  have L:=cluster_partition_occupancy F G z R S hR hS hd t p h1
  have U:=cluster_partition_occupancy F G z R S hR hS hd u (p.1,Fin.cons y p.2) h2
  change clusterOccupancy R (Fin.cons y p.2)=u.val at U
  rwa [cluster_cons_occupancy,L,eq_comm] at U

theorem cluster_occupation_pair_sum (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (t:Fin (k+1))(p:PhysicalJointSpace (ι⊕κ) k)(y:PhysSpace):
    (∑u:Fin (k+2),clusterOccupationPair F G z t u p y)=
      clusterOccupationPair F G z t t.succ p y+clusterOccupationPair F G z t t.castSucc p y:=by
  by_cases hy:‖y‖≤R
  · have H(u:Fin (k+2))(hu:u≠t.succ):clusterOccupationPair F G z t u p y=0:=by
      by_contra h
      apply hu
      apply Fin.ext
      simpa [hy] using cluster_occupation_pair_nonzero F G z R S hR hS hd t u p y h
    rw [Finset.sum_eq_single t.succ]
    · rw [H t.castSucc (by intro h;have hh:=congrArg Fin.val h;simp at hh)]
      simp
    · intro u _ hu; exact H u hu
    · simp
  · have H(u:Fin (k+2))(hu:u≠t.castSucc):clusterOccupationPair F G z t u p y=0:=by
      by_contra h
      apply hu
      apply Fin.ext
      simpa [hy] using cluster_occupation_pair_nonzero F G z R S hR hS hd t u p y h
    rw [Finset.sum_eq_single t.castSucc]
    · rw [H t.succ (by intro h;have hh:=congrArg Fin.val h;simp at hh)]
      simp
    · intro u _ hu; exact H u hu
    · simp

theorem actual_cluster_fock_pair_occupation_sum (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) k)(y:PhysSpace):
    inner ℝ ((actualClusterFockSectorTest F G z k).value p)
      ((actualClusterFockSectorTest F G z (k+1)).value (p.1,Fin.cons y p.2))=
      ∑t:Fin (k+1),(clusterOccupationPair F G z t t.succ p y+
        clusterOccupationPair F G z t t.castSucc p y):=by
  change inner ℝ (∑t:Fin (k+1),(clusterPartitionTest F G z t).value p)
    (∑u:Fin (k+2),(clusterPartitionTest F G z u).value (p.1,Fin.cons y p.2))=_
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro t _
  rw [inner_sum]
  exact cluster_occupation_pair_sum F G z R S hR hS hd t p y

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_occupation_pair_nonzero
#print axioms NeutralFrohlichFock.actual_cluster_fock_pair_occupation_sum
