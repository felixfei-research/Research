import FrohlichActualClusterRepulsionFactor
/-! Exact finite occupation convolution of physical intracluster
repulsion, and the vanishing cross Coulomb error in the original
unnormalized trial. -/
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure (ι⊕κ) n):=physical_sector_measure_haar n

def clusterCrossConstant (ι κ:Type*)[Fintype ι][Fintype κ](z:PhysSpace)(R S:ℝ):ℝ:=
  2*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*(‖z‖-R-S)⁻¹

theorem actual_cluster_sector_repulsion_bounds (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    actualSectorRepulsion F*‖G.graph.1‖^2+‖F.graph.1‖^2*actualSectorRepulsion G≤
      actualSectorRepulsion (actualNormalizedClusterSectorTest F G z)∧
    actualSectorRepulsion (actualNormalizedClusterSectorTest F G z)≤
      actualSectorRepulsion F*‖G.graph.1‖^2+‖F.graph.1‖^2*actualSectorRepulsion G+
      clusterCrossConstant ι κ z R S*(‖F.graph.1‖^2*‖G.graph.1‖^2):=by
  rw [actual_cluster_sector_repulsion F G z R S hR hS hd]
  have hp:0≤∫p,clusterCrossRepulsionDensity F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b):=
    integral_nonneg (fun p=>(cluster_cross_repulsion_density_bound F G z R S hR hS hd p).1)
  have hI:=cluster_cross_repulsion_density_integrable F G z R S hR hS hd
  have hM:=(cluster_labeled_mass_integral F G z).1.const_mul (clusterCrossConstant ι κ z R S)
  have hB:=integral_mono hI hM (fun p=>(cluster_cross_repulsion_density_bound F G z R S hR hS hd p).2)
  rw [integral_const_mul,(cluster_labeled_mass_integral F G z).2] at hB
  constructor <;> linarith

theorem cluster_cast_repulsion {n k:ℕ}(e:n=k)(F:PhysicalSectorTest (ι⊕κ) q n):
    actualSectorRepulsion (clusterCastTest e F)=actualSectorRepulsion F:=by subst k;rfl

theorem actual_cluster_fock_sector_repulsion_eq (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(k:ℕ):
    actualSectorRepulsion (actualClusterFockSectorTest F G z k)=
      ∑t:Fin (k+1),actualSectorRepulsion (clusterPartitionTest F G z t):=by
  unfold actualSectorRepulsion
  simp_rw [actual_cluster_fock_sector_pointwise_mass F G z R S hR hS hd,Finset.mul_sum]
  rw [integral_finset_sum _ (fun t _=>actual_sector_repulsion_integrable (clusterPartitionTest F G z t))]

theorem actual_cluster_fock_sector_repulsion_upper (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(k:ℕ):
    actualSectorRepulsion (actualClusterFockSectorTest F G z k)≤
      ∑t:Fin (k+1),(actualSectorRepulsion (F t.val)*‖(G (k-t.val)).graph.1‖^2+
      ‖(F t.val).graph.1‖^2*actualSectorRepulsion (G (k-t.val))+
      clusterCrossConstant ι κ z R S*(‖(F t.val).graph.1‖^2*‖(G (k-t.val)).graph.1‖^2)):=by
  rw [actual_cluster_fock_sector_repulsion_eq F G z R S hR hS hd]
  apply Finset.sum_le_sum
  intro t _
  unfold clusterPartitionTest
  rw [cluster_cast_repulsion]
  exact (actual_cluster_sector_repulsion_bounds (F t.val) (G (k-t.val)) z R S (hR _) (hS _) hd).2

theorem cluster_truncate_repulsion_zero {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n)(k:ℕ)(hk:K≤k):
    actualSectorRepulsion (truncatePhysicalSectorTest K F k)=0:=by
  rw [truncatePhysicalSectorTest,if_neg (not_lt.mpr hk)]
  simp [actualSectorRepulsion,zeroPhysicalSectorTest]

theorem actual_cluster_finite_fock_repulsion_upper (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n<K,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n<L,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S):
    (∑k∈Finset.range (K+L),actualSectorRepulsion (actualClusterFiniteFockTest K L F G z k))≤
      (∑a∈Finset.range K,actualSectorRepulsion (F a))*(∑b∈Finset.range L,‖(G b).graph.1‖^2)+
      (∑a∈Finset.range K,‖(F a).graph.1‖^2)*(∑b∈Finset.range L,actualSectorRepulsion (G b))+
      clusterCrossConstant ι κ z R S*((∑a∈Finset.range K,‖(F a).graph.1‖^2)*(∑b∈Finset.range L,‖(G b).graph.1‖^2)):=by
  let f':ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest K F n).graph.1‖^2
  let g':ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest L G n).graph.1‖^2
  let u':ℕ→ℝ:=fun n=>actualSectorRepulsion (truncatePhysicalSectorTest K F n)
  let v':ℕ→ℝ:=fun n=>actualSectorRepulsion (truncatePhysicalSectorTest L G n)
  let c:=clusterCrossConstant ι κ z R S
  have H:(∑k∈Finset.range (K+L),actualSectorRepulsion (actualClusterFiniteFockTest K L F G z k))≤
      ∑k∈Finset.range (K+L),∑t:Fin (k+1),(u' t.val*g' (k-t.val)+f' t.val*v' (k-t.val)+c*(f' t.val*g' (k-t.val))):=
    Finset.sum_le_sum (fun k _=>actual_cluster_fock_sector_repulsion_upper _ _ z R S
      (cluster_truncate_support_bound K F R hR) (cluster_truncate_support_bound L G S hS) hd k)
  have hU:=cluster_finite_convolution_weighted K L u' g' (fun _ _=>1)
    (cluster_truncate_repulsion_zero K F) (cluster_truncate_test_mass_zero L G)
  have hV:=cluster_finite_convolution_weighted K L f' v' (fun _ _=>1)
    (cluster_truncate_test_mass_zero K F) (cluster_truncate_repulsion_zero L G)
  have hM:=cluster_finite_convolution_weighted K L f' g' (fun _ _=>1)
    (cluster_truncate_test_mass_zero K F) (cluster_truncate_test_mass_zero L G)
  simp only [one_mul] at hU hV hM
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at H
  rw [hU,hV,hM] at H
  simp_rw [←Finset.mul_sum] at H
  -- Rewrite all four truncated sums on the actual active ranges.
  have hUf:(∑a∈Finset.range K,u' a)=∑a∈Finset.range K,actualSectorRepulsion (F a):=
    Finset.sum_congr rfl (fun a ha=>by simp [u',truncatePhysicalSectorTest,Finset.mem_range.mp ha])
  have hVf:(∑b∈Finset.range L,v' b)=∑b∈Finset.range L,actualSectorRepulsion (G b):=
    Finset.sum_congr rfl (fun b hb=>by simp [v',truncatePhysicalSectorTest,Finset.mem_range.mp hb])
  have hFf:(∑a∈Finset.range K,f' a)=∑a∈Finset.range K,‖(F a).graph.1‖^2:=
    Finset.sum_congr rfl (fun a ha=>by simp [f',truncatePhysicalSectorTest,Finset.mem_range.mp ha])
  have hGf:(∑b∈Finset.range L,g' b)=∑b∈Finset.range L,‖(G b).graph.1‖^2:=
    Finset.sum_congr rfl (fun b hb=>by simp [g',truncatePhysicalSectorTest,Finset.mem_range.mp hb])
  rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,hUf,hVf,hFf,hGf] at H
  exact H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_finite_fock_repulsion_upper
