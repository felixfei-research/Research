import FrohlichActualClusterKineticIsometry
/-! Orthogonality of derivatives for distinct occupation splits, and
exact kinetic convolution in the actual complete combined sector. -/
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure (ι⊕κ) n):=physical_sector_measure_haar n

theorem actual_cluster_jet_support_occupancy (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι⊕κ)(l:Fin 3)
    (hn:(actualClusterSectorTest F G z).jet (i,l) p≠0):
    clusterOccupancy R p.2=a:=by
  have H:∃s:(ι⊕κ)→Fin q,(actualClusterSectorTest F G z).jet (i,l) p s≠0:=by
    by_contra! H;apply hn;ext s;exact H s
  obtain ⟨s,hs⟩:=H
  have H':∃g:ClusterPermGroup ι κ a b,clusterTermJet F G z p s g i l≠0:=by
    by_contra! H;apply hs;rw [actual_cluster_wave_jet_sum];simp [H]
  obtain ⟨g,hg⟩:=H'
  have hz:clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm i) l≠0:=by
    intro h0;apply hg;simp [clusterTermJet,h0]
  obtain ⟨_,_,L,R'⟩:=cluster_labeled_jet_support F G z R S hR hS _ _ _ _ hz
  have H:=cluster_occupancy_labeled R S z hd (physicalJointPerm g.1 g.2 p).2 L R'
  change clusterOccupancy R (p.2∘g.2)=a at H
  rwa [cluster_occupancy_perm] at H

theorem actual_normalized_cluster_jet_occupancy (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι⊕κ)(l:Fin 3)
    (hn:(actualNormalizedClusterSectorTest F G z).jet (i,l) p≠0):
    clusterOccupancy R p.2=a:=by
  apply actual_cluster_jet_support_occupancy F G z R S hR hS hd p i l
  intro hz
  apply hn
  rw [actualNormalizedClusterSectorTest,complex_physical_scale_jet,Pi.smul_apply,hz,smul_zero]

theorem cluster_cast_normalized_jet_occupancy {k:ℕ}(e:a+b=k)
    (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) k)(i:ι⊕κ)(l:Fin 3)
    (hn:(clusterCastTest e (actualNormalizedClusterSectorTest F G z)).jet (i,l) p≠0):
    clusterOccupancy R p.2=a:=by
  subst k
  exact actual_normalized_cluster_jet_occupancy F G z R S hR hS hd p i l hn

theorem cluster_partition_jet_occupancy {k:ℕ}(F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(t:Fin (k+1))(p:PhysicalJointSpace (ι⊕κ) k)(i:ι⊕κ)(l:Fin 3)
    (hn:(clusterPartitionTest F G z t).jet (i,l) p≠0):
    clusterOccupancy R p.2=t.val:=by
  exact cluster_cast_normalized_jet_occupancy _ (F t.val) (G (k-t.val)) z R S (hR _) (hS _) hd p i l hn

theorem cluster_partition_jet_different_zero (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (k:ℕ)(t u:Fin (k+1))(htu:t≠u)(p:PhysicalJointSpace (ι⊕κ) k)(i:ι⊕κ)(l:Fin 3):
    (clusterPartitionTest F G z t).jet (i,l) p=0∨(clusterPartitionTest F G z u).jet (i,l) p=0:=by
  by_contra! H
  have H1:=cluster_partition_jet_occupancy F G z R S hR hS hd t p i l H.1
  have H2:=cluster_partition_jet_occupancy F G z R S hR hS hd u p i l H.2
  exact htu (Fin.ext (H1.symm.trans H2))

theorem actual_cluster_fock_sector_jet_sum (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(k:ℕ)(p:PhysicalJointSpace (ι⊕κ) k)(j:(ι⊕κ)×Fin 3):
    (actualClusterFockSectorTest F G z k).jet j p=∑t:Fin (k+1),(clusterPartitionTest F G z t).jet j p:=by
  unfold PhysicalSectorTest.jet
  change (fderiv ℝ (fun p=>∑t:Fin (k+1),(clusterPartitionTest F G z t).value p) p) _=_
  rw [fderiv_fun_sum (fun t _=>((clusterPartitionTest F G z t).smooth.differentiable le_rfl p)),ContinuousLinearMap.sum_apply]

theorem actual_cluster_fock_sector_jet_pointwise (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (k:ℕ)(p:PhysicalJointSpace (ι⊕κ) k)(i:ι⊕κ)(l:Fin 3):
    ‖(actualClusterFockSectorTest F G z k).jet (i,l) p‖^2=∑t:Fin (k+1),‖(clusterPartitionTest F G z t).jet (i,l) p‖^2:=by
  let w:=fun t:Fin (k+1)=>(clusterPartitionTest F G z t).jet (i,l) p
  rw [actual_cluster_fock_sector_jet_sum]
  change ‖∑t,w t‖^2=_
  rw [←real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum]
  have H(t:Fin (k+1)):∑u:Fin (k+1),inner ℝ (w u) (w t)=‖w t‖^2:=by
    rw [Finset.sum_eq_single t]
    · exact real_inner_self_eq_norm_sq _
    · intro u _ h
      rcases cluster_partition_jet_different_zero F G z R S hR hS hd k u t h p i l with H|H
      · change w u=0 at H;simp [H]
      · change w t=0 at H;simp [H]
    · simp
  simp_rw [H]
  rfl

theorem cluster_cast_kinetic {n k:ℕ}(e:n=k)(F:PhysicalSectorTest (ι⊕κ) q n):
    (∑j:(ι⊕κ)×Fin 3,‖(clusterCastTest e F).graph.2 j‖^2)=∑j:(ι⊕κ)×Fin 3,‖F.graph.2 j‖^2:=by subst k;rfl

theorem actual_cluster_fock_sector_kinetic (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(k:ℕ):
    (∑j:(ι⊕κ)×Fin 3,‖(actualClusterFockSectorTest F G z k).graph.2 j‖^2)=
      ∑t:Fin (k+1),((∑j:ι×Fin 3,‖(F t.val).graph.2 j‖^2)*‖(G (k-t.val)).graph.1‖^2+
        ‖(F t.val).graph.1‖^2*(∑j:κ×Fin 3,‖(G (k-t.val)).graph.2 j‖^2)):=by
  have hJ(j:(ι⊕κ)×Fin 3):‖(actualClusterFockSectorTest F G z k).graph.2 j‖^2=
    ∫p,‖(actualClusterFockSectorTest F G z k).jet j p‖^2 ∂physicalSectorMeasure (ι⊕κ) k:=by
    unfold PhysicalSectorTest.graph;rw [lp_sq_norm_actual_integral]
  simp_rw [hJ]
  have hP(j:(ι⊕κ)×Fin 3)(p:PhysicalJointSpace (ι⊕κ) k):‖(actualClusterFockSectorTest F G z k).jet j p‖^2=
    ∑t:Fin (k+1),‖(clusterPartitionTest F G z t).jet j p‖^2:=by
    rcases j with ⟨i,l⟩;exact actual_cluster_fock_sector_jet_pointwise F G z R S hR hS hd k p i l
  simp_rw [hP]
  have hInt(j:(ι⊕κ)×Fin 3):
      (∫p,∑t:Fin (k+1),‖(clusterPartitionTest F G z t).jet j p‖^2 ∂physicalSectorMeasure (ι⊕κ) k)=
        ∑t:Fin (k+1),‖(clusterPartitionTest F G z t).graph.2 j‖^2:=by
    rw [integral_finset_sum _ (fun t _=>((physical_sector_test_memLp (clusterPartitionTest F G z t)).2 j).integrable_norm_pow (by norm_num))]
    apply Finset.sum_congr rfl
    intro t _
    unfold PhysicalSectorTest.graph;rw [lp_sq_norm_actual_integral]
  simp_rw [hInt]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold clusterPartitionTest
  rw [cluster_cast_kinetic]
  exact actual_normalized_cluster_sector_kinetic (F t.val) (G (k-t.val)) z R S (hR _) (hS _) hd

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_fock_sector_kinetic
