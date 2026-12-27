import FrohlichActualClusterFieldPairBound
/-! Full finite occupation field factorization with uniform inverse-square
error on the same compact cluster trial used by the mass, kinetic and
repulsion identities. The endpoint adjacent zero sectors are retained. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q k:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

theorem actual_cluster_fock_sector_field_bound (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(k:ℕ):
    ‖actualSectorFieldExpectation (actualClusterFockSectorTest F G z k) (actualClusterFockSectorTest F G z (k+1))-
      ∑t:Fin (k+1),(actualSectorFieldExpectation (F t.val) (F (t.val+1))*‖(G (k-t.val)).graph.1‖^2+
        ‖(F t.val).graph.1‖^2*actualSectorFieldExpectation (G (k-t.val)) (G (k-t.val+1)))‖≤
      ∑t:Fin (k+1),(clusterRemoteFieldConstant κ z R S*(actualSectorFieldL1 (F t.val) (F (t.val+1))*‖(G (k-t.val)).graph.1‖^2)+
      clusterRemoteFieldConstant ι z R S*(‖(F t.val).graph.1‖^2*actualSectorFieldL1 (G (k-t.val)) (G (k-t.val+1)))):=by
  rw [actual_cluster_fock_sector_field_sum F G z R S hR hS hd k,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t _
  rw [show clusterOccupationField F G z t t.succ+clusterOccupationField F G z t t.castSucc-
      (actualSectorFieldExpectation (F t.val) (F (t.val+1))*‖(G (k-t.val)).graph.1‖^2+
        ‖(F t.val).graph.1‖^2*actualSectorFieldExpectation (G (k-t.val)) (G (k-t.val+1)))=
      (clusterOccupationField F G z t t.succ-actualSectorFieldExpectation (F t.val) (F (t.val+1))*‖(G (k-t.val)).graph.1‖^2)+
      (clusterOccupationField F G z t t.castSucc-‖(F t.val).graph.1‖^2*actualSectorFieldExpectation (G (k-t.val)) (G (k-t.val+1))) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    (cluster_occupation_left_bound F G z R S hR hS hd t) (cluster_occupation_right_bound F G z R S hR hS hd t))

theorem actual_sector_field_zero_left {I:Type*}[Fintype I][DecidableEq I]
    (F:PhysicalSectorTest I q k)(V:PhysicalSectorTest I q (k+1))(h:F.value=0):
    actualSectorFieldExpectation F V=0∧actualSectorFieldL1 F V=0:=by
  simp [actualSectorFieldExpectation,actualSectorFieldL1,clusterVertexIntegral,sectDensityJoint,sectorFieldDensity,h]

theorem actual_sector_field_zero_right {I:Type*}[Fintype I][DecidableEq I]
    (F:PhysicalSectorTest I q k)(V:PhysicalSectorTest I q (k+1))(h:V.value=0):
    actualSectorFieldExpectation F V=0∧actualSectorFieldL1 F V=0:=by
  simp [actualSectorFieldExpectation,actualSectorFieldL1,clusterVertexIntegral,sectDensityJoint,sectorFieldDensity,h]

theorem cluster_truncate_field_zero {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n)(k:ℕ)(hk:K≤k):
    actualSectorFieldExpectation (truncatePhysicalSectorTest K F k) (truncatePhysicalSectorTest K F (k+1))=0∧
    actualSectorFieldL1 (truncatePhysicalSectorTest K F k) (truncatePhysicalSectorTest K F (k+1))=0:=by
  apply actual_sector_field_zero_left
  simp [truncatePhysicalSectorTest,not_lt.mpr hk,zeroPhysicalSectorTest]

theorem cluster_truncate_field_endpoint {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n)(k:ℕ)(hk:K≤k+1):
    actualSectorFieldExpectation (truncatePhysicalSectorTest K F k) (truncatePhysicalSectorTest K F (k+1))=0∧
    actualSectorFieldL1 (truncatePhysicalSectorTest K F k) (truncatePhysicalSectorTest K F (k+1))=0:=by
  apply actual_sector_field_zero_right
  simp [truncatePhysicalSectorTest,not_lt.mpr hk,zeroPhysicalSectorTest]

def actualFiniteField {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n):ℝ:=
  ∑n∈Finset.range K,actualSectorFieldExpectation (truncatePhysicalSectorTest K F n) (truncatePhysicalSectorTest K F (n+1))

def actualFiniteFieldL1 {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n):ℝ:=
  ∑n∈Finset.range K,actualSectorFieldL1 (truncatePhysicalSectorTest K F n) (truncatePhysicalSectorTest K F (n+1))

theorem cluster_finite_convolution_product (K L:ℕ)(f g:ℕ→ℝ)
    (hf:∀n,K≤n→f n=0)(hg:∀n,L≤n→g n=0):
    (∑k∈Finset.range (K+L),∑t:Fin (k+1),f t.val*g (k-t.val))=
      (∑a∈Finset.range K,f a)*(∑b∈Finset.range L,g b):=by
  have H:=cluster_finite_convolution_weighted K L f g (fun _ _=>1) hf hg
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simpa only [one_mul] using H

theorem actual_cluster_finite_fock_field_bound (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n<K,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n<L,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S):
    ‖(∑k∈Finset.range (K+L),actualSectorFieldExpectation (actualClusterFiniteFockTest K L F G z k)
        (actualClusterFiniteFockTest K L F G z (k+1)))-
      (actualFiniteField K F*(∑b∈Finset.range L,‖(G b).graph.1‖^2)+
        (∑a∈Finset.range K,‖(F a).graph.1‖^2)*actualFiniteField L G)‖≤
      clusterRemoteFieldConstant κ z R S*(actualFiniteFieldL1 K F*(∑b∈Finset.range L,‖(G b).graph.1‖^2))+
      clusterRemoteFieldConstant ι z R S*((∑a∈Finset.range K,‖(F a).graph.1‖^2)*actualFiniteFieldL1 L G):=by
  let f:ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest K F n).graph.1‖^2
  let g:ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest L G n).graph.1‖^2
  let u:ℕ→ℝ:=fun n=>actualSectorFieldExpectation (truncatePhysicalSectorTest K F n) (truncatePhysicalSectorTest K F (n+1))
  let v:ℕ→ℝ:=fun n=>actualSectorFieldExpectation (truncatePhysicalSectorTest L G n) (truncatePhysicalSectorTest L G (n+1))
  let U:ℕ→ℝ:=fun n=>actualSectorFieldL1 (truncatePhysicalSectorTest K F n) (truncatePhysicalSectorTest K F (n+1))
  let V:ℕ→ℝ:=fun n=>actualSectorFieldL1 (truncatePhysicalSectorTest L G n) (truncatePhysicalSectorTest L G (n+1))
  let c:=clusterRemoteFieldConstant κ z R S
  let d:=clusterRemoteFieldConstant ι z R S
  let T:=fun k=>actualSectorFieldExpectation (actualClusterFiniteFockTest K L F G z k) (actualClusterFiniteFockTest K L F G z (k+1))
  have hB(k:ℕ):‖T k-(∑t:Fin (k+1),(u t.val*g (k-t.val)+f t.val*v (k-t.val)))‖≤
    ∑t:Fin (k+1),(c*(U t.val*g (k-t.val))+d*(f t.val*V (k-t.val))):=
    actual_cluster_fock_sector_field_bound _ _ z R S (cluster_truncate_support_bound K F R hR)
      (cluster_truncate_support_bound L G S hS) hd k
  have H:‖∑k∈Finset.range (K+L),(T k-∑t:Fin (k+1),(u t.val*g (k-t.val)+f t.val*v (k-t.val)))‖≤
    ∑k∈Finset.range (K+L),∑t:Fin (k+1),(c*(U t.val*g (k-t.val))+d*(f t.val*V (k-t.val))):=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _=>hB k))
  have hf:=cluster_truncate_test_mass_zero K F
  have hg:=cluster_truncate_test_mass_zero L G
  have hu:∀n,K≤n→u n=0:=fun n hn=>(cluster_truncate_field_zero K F n hn).1
  have hv:∀n,L≤n→v n=0:=fun n hn=>(cluster_truncate_field_zero L G n hn).1
  have hU:∀n,K≤n→U n=0:=fun n hn=>(cluster_truncate_field_zero K F n hn).2
  have hV:∀n,L≤n→V n=0:=fun n hn=>(cluster_truncate_field_zero L G n hn).2
  rw [Finset.sum_sub_distrib] at H
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at H
  rw [cluster_finite_convolution_product K L u g hu hg,
      cluster_finite_convolution_product K L f v hf hv,
      cluster_finite_convolution_product K L U g hU hg,
      cluster_finite_convolution_product K L f V hf hV] at H
  have f0:(∑a∈Finset.range K,f a)=∑a∈Finset.range K,‖(F a).graph.1‖^2:=
    Finset.sum_congr rfl (fun a ha=>by simp [f,truncatePhysicalSectorTest,Finset.mem_range.mp ha])
  have g0:(∑b∈Finset.range L,g b)=∑b∈Finset.range L,‖(G b).graph.1‖^2:=
    Finset.sum_congr rfl (fun b hb=>by simp [g,truncatePhysicalSectorTest,Finset.mem_range.mp hb])
  rw [f0,g0] at H
  exact H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_fock_sector_field_bound
#print axioms NeutralFrohlichFock.actual_cluster_finite_fock_field_bound
