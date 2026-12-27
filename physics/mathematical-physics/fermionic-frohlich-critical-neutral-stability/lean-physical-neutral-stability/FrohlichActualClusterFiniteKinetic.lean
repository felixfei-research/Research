import FrohlichActualClusterFockKinetic
import FrohlichActualThermalRayleigh
/-! Exact total electronic kinetic additivity on the same actual
finite compact Fock trial constructed in the mass/number theorem. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q:ℕ}

theorem cluster_truncate_test_kinetic_zero (K:ℕ)(F:∀n,PhysicalSectorTest ι q n)(n:ℕ)(hn:K≤n):
    (∑j:ι×Fin 3,‖(truncatePhysicalSectorTest K F n).graph.2 j‖^2)=0:=by
  rw [truncatePhysicalSectorTest,if_neg (not_lt.mpr hn),zero_physical_sector_test_graph]
  simp

theorem actual_cluster_finite_fock_kinetic (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n<K,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n<L,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S):
    let f:=fun n=>‖(F n).graph.1‖^2
    let g:=fun n=>‖(G n).graph.1‖^2
    let u:=fun n=>∑j:ι×Fin 3,‖(F n).graph.2 j‖^2
    let v:=fun n=>∑j:κ×Fin 3,‖(G n).graph.2 j‖^2
    let T:=fun k=>∑j:(ι⊕κ)×Fin 3,‖(actualClusterFiniteFockTest K L F G z k).graph.2 j‖^2
    (∑k∈Finset.range (K+L),T k)=
      (∑a∈Finset.range K,u a)*(∑b∈Finset.range L,g b)+
      (∑a∈Finset.range K,f a)*(∑b∈Finset.range L,v b):=by
  intro f g u v T
  let f':ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest K F n).graph.1‖^2
  let g':ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest L G n).graph.1‖^2
  let u':ℕ→ℝ:=fun n=>∑j:ι×Fin 3,‖(truncatePhysicalSectorTest K F n).graph.2 j‖^2
  let v':ℕ→ℝ:=fun n=>∑j:κ×Fin 3,‖(truncatePhysicalSectorTest L G n).graph.2 j‖^2
  have hT(k:ℕ):T k=∑t:Fin (k+1),(u' t.val*g' (k-t.val)+f' t.val*v' (k-t.val)):=
    actual_cluster_fock_sector_kinetic _ _ z R S (cluster_truncate_support_bound K F R hR) (cluster_truncate_support_bound L G S hS) hd k
  have hU:=cluster_finite_convolution_weighted K L u' g' (fun _ _=>1)
    (cluster_truncate_test_kinetic_zero K F) (cluster_truncate_test_mass_zero L G)
  have hV:=cluster_finite_convolution_weighted K L f' v' (fun _ _=>1)
    (cluster_truncate_test_mass_zero K F) (cluster_truncate_test_kinetic_zero L G)
  simp only [one_mul] at hU hV
  simp_rw [hT,Finset.sum_add_distrib]
  rw [hU,hV]
  simp_rw [Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    simp [u',g',u,g,truncatePhysicalSectorTest,Finset.mem_range.mp ha,Finset.mem_range.mp hb]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    simp [f',v',f,v,truncatePhysicalSectorTest,Finset.mem_range.mp ha,Finset.mem_range.mp hb]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_finite_fock_kinetic
