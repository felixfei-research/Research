import FrohlichActualClusterOccupancy
/-! The complete finite convolution at a fixed total phonon occupation,
including all possible splits; its L² mass is the exact sum of the
product masses. -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure (ι⊕κ) n):=physical_sector_measure_haar n

def actualClusterFockSectorTest (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(k:ℕ):PhysicalSectorTest (ι⊕κ) q k where
  value:=fun p=>∑t:Fin (k+1),(clusterPartitionTest F G z t).value p
  smooth:=ContDiff.sum (fun t _=>(clusterPartitionTest F G z t).smooth)
  compact:=by
    have H(s:Finset (Fin (k+1))):HasCompactSupport (fun p=>∑t∈s,(clusterPartitionTest F G z t).value p):=by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty];exact HasCompactSupport.zero
      | insert t s ht ih =>
        simp_rw [Finset.sum_insert ht]
        exact (clusterPartitionTest F G z t).compact.add ih
    exact H Finset.univ
  fermionic:=by
    intro X t s i j hij
    let L:ComplexSpinTensor (ι⊕κ) q→L[ℂ]ℂ:=EuclideanSpace.proj (s∘Equiv.swap i j)
    let R:ComplexSpinTensor (ι⊕κ) q→L[ℂ]ℂ:=EuclideanSpace.proj s
    change L (∑n:Fin (k+1),(clusterPartitionTest F G z n).value (X∘Equiv.swap i j,t))=
      -(R (∑n:Fin (k+1),(clusterPartitionTest F G z n).value (X,t)))
    rw [map_sum,map_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact (clusterPartitionTest F G z n).fermionic X t s i j hij
  bosonic:=by
    intro X e t
    apply Finset.sum_congr rfl
    intro n _
    exact (clusterPartitionTest F G z n).bosonic X e t

theorem cluster_partition_different_zero (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (k:ℕ)(t u:Fin (k+1))(htu:t≠u)(p:PhysicalJointSpace (ι⊕κ) k):
    (clusterPartitionTest F G z t).value p=0∨(clusterPartitionTest F G z u).value p=0:=by
  by_contra! H
  have H1:=cluster_partition_occupancy F G z R S hR hS hd t p H.1
  have H2:=cluster_partition_occupancy F G z R S hR hS hd u p H.2
  exact htu (Fin.ext (H1.symm.trans H2))

theorem actual_cluster_fock_sector_pointwise_mass (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (k:ℕ)(p:PhysicalJointSpace (ι⊕κ) k):
    ‖(actualClusterFockSectorTest F G z k).value p‖^2=
      ∑t:Fin (k+1),‖(clusterPartitionTest F G z t).value p‖^2:=by
  let w:=fun t:Fin (k+1)=>(clusterPartitionTest F G z t).value p
  change ‖∑t,w t‖^2=_
  rw [←real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum]
  have H(t:Fin (k+1)):∑u:Fin (k+1),inner ℝ (w u) (w t)=‖w t‖^2:=by
    rw [Finset.sum_eq_single t]
    · exact real_inner_self_eq_norm_sq _
    · intro u _ h
      rcases cluster_partition_different_zero F G z R S hR hS hd k u t h p with H|H
      · change w u=0 at H;simp [H]
      · change w t=0 at H;simp [H]
    · simp
  simp_rw [H]
  rfl

theorem actual_cluster_fock_sector_mass (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (k:ℕ):
    ‖(actualClusterFockSectorTest F G z k).graph.1‖^2=
      ∑t:Fin (k+1),‖(F t.val).graph.1‖^2*‖(G (k-t.val)).graph.1‖^2:=by
  unfold PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral]
  simp_rw [actual_cluster_fock_sector_pointwise_mass F G z R S hR hS hd]
  rw [integral_finset_sum _ (fun t _=>(physical_sector_test_memLp (clusterPartitionTest F G z t)).1.integrable_norm_pow (by norm_num))]
  apply Finset.sum_congr rfl
  intro t _
  have H:=cluster_partition_mass F G z R S hR hS hd t
  unfold PhysicalSectorTest.graph at H
  rw [lp_sq_norm_actual_integral] at H
  exact H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_fock_sector_mass
