import FrohlichActualClusterFieldCast
/-! Integrate the exact occupation-pair decomposition through the
original singular field vertex. All finite interchanges are justified
by actual compact smooth test integrability. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q k:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

def clusterOccupationDensity (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1))(u:Fin (k+2)):((ι⊕κ)→PhysSpace)×PhysSpace→ℝ:=
  sectDensityJoint (clusterPartitionTest F G z t).value (clusterPartitionTest F G z u).value

theorem cluster_occupation_density_regular (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1))(u:Fin (k+2)):
    ContDiff ℝ 1 (clusterOccupationDensity F G z t u)∧
    HasCompactSupport (clusterOccupationDensity F G z t u):=by
  have H:=actual_sector_joint_density_C1 (clusterPartitionTest F G z t).value (clusterPartitionTest F G z u).value
    (clusterPartitionTest F G z t).smooth (clusterPartitionTest F G z u).smooth (clusterPartitionTest F G z u).compact
  exact ⟨H.1,H.2.1⟩

theorem cluster_occupation_density_integrable (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1))(u:Fin (k+2))(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):
    Integrable (fun p=>clusterOccupationPair F G z t u (X,p) y) (ν k):=
  any_sect_field_pair_integrable (clusterPartitionTest F G z t).value (clusterPartitionTest F G z u).value
    (clusterPartitionTest F G z t).smooth.continuous (clusterPartitionTest F G z u).smooth.continuous
    (clusterPartitionTest F G z t).compact X y

theorem actual_cluster_fock_density_sum (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (X:(ι⊕κ)→PhysSpace)(y:PhysSpace):
    sectDensityJoint (actualClusterFockSectorTest F G z k).value (actualClusterFockSectorTest F G z (k+1)).value (X,y)=
      ∑t:Fin (k+1),(clusterOccupationDensity F G z t t.succ (X,y)+clusterOccupationDensity F G z t t.castSucc (X,y)):=by
  unfold sectDensityJoint sectorFieldDensity
  simp_rw [actual_cluster_fock_pair_occupation_sum F G z R S hR hS hd (X,_) y]
  have hI(t:Fin (k+1)):Integrable (fun p=>clusterOccupationPair F G z t t.succ (X,p) y+
      clusterOccupationPair F G z t t.castSucc (X,p) y) (ν k):=
    (cluster_occupation_density_integrable F G z t t.succ X y).add
      (cluster_occupation_density_integrable F G z t t.castSucc X y)
  rw [integral_finset_sum _ (fun t _=>hI t)]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_add (cluster_occupation_density_integrable F G z t t.succ X y)
    (cluster_occupation_density_integrable F G z t t.castSucc X y)]
  rfl

theorem cluster_vertex_integral_add {I:Type*}[Fintype I][DecidableEq I]
    (u v:(I→PhysSpace)×PhysSpace→ℝ)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)
    (hv:ContDiff ℝ 1 v)(hd:HasCompactSupport v):
    clusterVertexIntegral (u+v)=clusterVertexIntegral u+clusterVertexIntegral v:=by
  unfold clusterVertexIntegral
  have H(X:I→PhysSpace)(i:I):
      (∫y,physicalCoulombField (X i) y*(u+v) (X,y))=
      (∫y,physicalCoulombField (X i) y*u (X,y))+(∫y,physicalCoulombField (X i) y*v (X,y)):=by
    simp only [Pi.add_apply,mul_add]
    exact integral_add (cluster_coulomb_slice_integrable u hu hc X i) (cluster_coulomb_slice_integrable v hv hd X i)
  simp_rw [H,Finset.sum_add_distrib]
  exact integral_add (integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable u hu hc i))
    (integrable_finset_sum _ (fun i _=>fixed_any_particle_coulomb_expectation_integrable v hv hd i))

theorem cluster_vertex_integral_finset {I J:Type*}[Fintype I][DecidableEq I]
    (s:Finset J)(u:J→(I→PhysSpace)×PhysSpace→ℝ)
    (hu:∀j∈s,ContDiff ℝ 1 (u j))(hc:∀j∈s,HasCompactSupport (u j)):
    clusterVertexIntegral (fun p=>∑j∈s,u j p)=∑j∈s,clusterVertexIntegral (u j):=by
  unfold clusterVertexIntegral
  have H(X:I→PhysSpace)(i:I):
      (∫y,physicalCoulombField (X i) y*(∑j∈s,u j (X,y)))=
        ∑j∈s,∫y,physicalCoulombField (X i) y*u j (X,y):=by
    simp_rw [Finset.mul_sum]
    exact integral_finset_sum _ (fun j hj=>cluster_coulomb_slice_integrable (u j) (hu j hj) (hc j hj) X i)
  simp_rw [H]
  have HH(X:I→PhysSpace):(∑i:I,∑j∈s,∫y,physicalCoulombField (X i) y*u j (X,y))=
    ∑j∈s,∑i:I,∫y,physicalCoulombField (X i) y*u j (X,y):=Finset.sum_comm
  simp_rw [HH]
  exact integral_finset_sum _ (fun j hj=>integrable_finset_sum _ (fun i _=>
    fixed_any_particle_coulomb_expectation_integrable (u j) (hu j hj) (hc j hj) i))

def actualSectorFieldExpectation {I:Type*}[Fintype I][DecidableEq I]
    (F:PhysicalSectorTest I q k)(V:PhysicalSectorTest I q (k+1)):ℝ:=
  2*Real.sqrt ((k:ℝ)+1)*clusterVertexIntegral (sectDensityJoint F.value V.value)

def clusterOccupationField (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(t:Fin (k+1))(u:Fin (k+2)):ℝ:=
  actualSectorFieldExpectation (clusterPartitionTest F G z t) (clusterPartitionTest F G z u)

theorem actual_cluster_fock_sector_field_sum (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (k:ℕ):
    actualSectorFieldExpectation (actualClusterFockSectorTest F G z k) (actualClusterFockSectorTest F G z (k+1))=
      ∑t:Fin (k+1),(clusterOccupationField F G z t t.succ+clusterOccupationField F G z t t.castSucc):=by
  unfold actualSectorFieldExpectation
  rw [show sectDensityJoint (actualClusterFockSectorTest F G z k).value (actualClusterFockSectorTest F G z (k+1)).value=
    fun p=>∑t:Fin (k+1),(clusterOccupationDensity F G z t t.succ (p.1,p.2)+clusterOccupationDensity F G z t t.castSucc (p.1,p.2)) from
    funext (fun p=>actual_cluster_fock_density_sum F G z R S hR hS hd p.1 p.2)]
  have H(t:Fin (k+1)):=cluster_occupation_density_regular F G z t t.succ
  have H'(t:Fin (k+1)):=cluster_occupation_density_regular F G z t t.castSucc
  rw [cluster_vertex_integral_finset _ _ (fun t _=>(H t).1.add (H' t).1) (fun t _=>(H t).2.add (H' t).2)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have HH:=cluster_vertex_integral_add _ _ (H t).1 (H t).2 (H' t).1 (H' t).2
  change clusterVertexIntegral (fun p=>clusterOccupationDensity F G z t t.succ (p.1,p.2)+clusterOccupationDensity F G z t t.castSucc (p.1,p.2))=_ at HH
  rw [HH]
  unfold clusterOccupationField actualSectorFieldExpectation clusterOccupationDensity
  ring

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_fock_density_sum
#print axioms NeutralFrohlichFock.actual_cluster_fock_sector_field_sum
