import FrohlichActualClusterIsometry
/-! The actual localized boson product sectors with different first
cluster occupation number are orthogonal: a nonzero configuration
determines its occupation number exactly. This uses disjoint physical
supports rather than postulating a Fock tensor factorization. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

def clusterOccupancy {k:ℕ}(R:ℝ)(t:Sector k):ℕ:=
  ∑j:Fin k,if ‖t j‖≤R then 1 else 0

theorem cluster_occupancy_perm {k:ℕ}(R:ℝ)(t:Sector k)(τ:Equiv.Perm (Fin k)):
    clusterOccupancy R (t∘τ)=clusterOccupancy R t:=
  Equiv.sum_comp τ (fun j=>if ‖t j‖≤R then 1 else 0)

theorem cluster_occupancy_labeled (R S:ℝ)(z:PhysSpace)(hd:0<‖z‖-R-S)(t:Sector (a+b))
    (hL:∀i:Fin a,‖t (Fin.castAdd b i)‖≤R)(hR:∀j:Fin b,‖t (Fin.natAdd a j)-z‖≤S):
    clusterOccupancy R t=a:=by
  unfold clusterOccupancy
  rw [Fin.sum_univ_add]
  have hr(j:Fin b):¬‖t (Fin.natAdd a j)‖≤R:=by
    intro hj
    exact (Set.disjoint_left.mp (cluster_balls_disjoint z R S hd) hj (hR j))
  simp only [hL,if_true,hr,if_false,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_zero,add_zero] <;> rfl

theorem actual_cluster_wave_support_occupancy (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(hn:actualClusterWave F G z p≠0):
    clusterOccupancy R p.2=a:=by
  have H:∃s:(ι⊕κ)→Fin q,actualClusterWave F G z p s≠0:=by
    by_contra! H
    apply hn
    ext s
    exact H s
  obtain ⟨s,hs⟩:=H
  have H':∃g:ClusterPermGroup ι κ a b,clusterTerm F G z p s g≠0:=by
    by_contra! H
    apply hs
    rw [actual_cluster_wave_apply]
    change (∑π:Equiv.Perm (ι⊕κ),∑τ:Equiv.Perm (Fin (a+b)),clusterTerm F G z p s (π,τ))=0
    simp [H]
  obtain ⟨g,hg⟩:=H'
  have hz:actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p) (s∘g.1)≠0:=by
    intro h0;apply hg;simp [clusterTerm,h0]
  obtain ⟨_,_,L,R'⟩:=cluster_labeled_support F G z R S hR hS _ _ hz
  have H:=cluster_occupancy_labeled R S z hd (physicalJointPerm g.1 g.2 p).2 L R'
  change clusterOccupancy R (p.2∘g.2)=a at H
  rwa [cluster_occupancy_perm] at H

theorem actual_normalized_cluster_support_occupancy (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))
    (hn:(actualNormalizedClusterSectorTest F G z).value p≠0):
    clusterOccupancy R p.2=a:=by
  apply actual_cluster_wave_support_occupancy F G z R S hR hS hd p
  intro H
  apply hn
  change (clusterNormalization ι κ a b:ℂ)•actualClusterWave F G z p=0
  rw [H,smul_zero]

def clusterCastTest {n k:ℕ}(e:n=k)(F:PhysicalSectorTest (ι⊕κ) q n):PhysicalSectorTest (ι⊕κ) q k:=e ▸ F

theorem cluster_cast_mass {n k:ℕ}(e:n=k)(F:PhysicalSectorTest (ι⊕κ) q n):
    ‖(clusterCastTest e F).graph.1‖^2=‖F.graph.1‖^2:=by subst k;rfl

theorem cluster_cast_normalized_occupancy {k:ℕ}(e:a+b=k)
    (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) k)
    (hn:(clusterCastTest e (actualNormalizedClusterSectorTest F G z)).value p≠0):
    clusterOccupancy R p.2=a:=by
  subst k
  exact actual_normalized_cluster_support_occupancy F G z R S hR hS hd p hn

def clusterPartitionTest {k:ℕ}(F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1)):PhysicalSectorTest (ι⊕κ) q k:=
  clusterCastTest (Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)) (actualNormalizedClusterSectorTest (F t.val) (G (k-t.val)) z)

theorem cluster_partition_mass {k:ℕ}(F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(t:Fin (k+1)):
    ‖(clusterPartitionTest F G z t).graph.1‖^2=‖(F t.val).graph.1‖^2*‖(G (k-t.val)).graph.1‖^2:=by
  unfold clusterPartitionTest
  rw [cluster_cast_mass]
  exact actual_normalized_cluster_sector_isometry (F t.val) (G (k-t.val)) z R S (hR _) (hS _) hd

theorem cluster_partition_occupancy {k:ℕ}(F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(t:Fin (k+1))(p:PhysicalJointSpace (ι⊕κ) k)
    (hn:(clusterPartitionTest F G z t).value p≠0):
    clusterOccupancy R p.2=t.val:=by
  unfold clusterPartitionTest at hn
  exact cluster_cast_normalized_occupancy _ (F t.val) (G (k-t.val)) z R S (hR _) (hS _) hd p hn

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_normalized_cluster_support_occupancy
#print axioms NeutralFrohlichFock.cluster_partition_mass
#print axioms NeutralFrohlichFock.cluster_partition_occupancy
