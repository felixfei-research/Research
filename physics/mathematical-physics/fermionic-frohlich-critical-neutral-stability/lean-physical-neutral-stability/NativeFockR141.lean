import NativeFockR140
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

def sectorTestValues {q:ℕ}(F:∀ n,PhysicalSectorTest ι q n)(n:ℕ):=
  (F n).value

theorem sector_test_mass_sum {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    integratedCoreMass K (sectorTestValues F)=∑ n∈Finset.range (K+1),‖(F n).graph.1‖^2 := by
  unfold integratedCoreMass jointFockMass finiteFockEnergy
  rw [integral_finset_sum _ (fun n _=>by
    rw [particleVolume_eq_volume]
    exact compact_joint_energy_integrable _ (F n).smooth.continuous (F n).compact)]
  simp_rw [physical_sector_graph_mass_exact]
  rfl

theorem sector_test_number_sum {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    integratedCoreNumber K (sectorTestValues F)=∑ n∈Finset.range (K+1),(n:ℝ)*‖(F n).graph.1‖^2 := by
  unfold integratedCoreNumber unshiftedNumberActual
  rw [integral_finset_sum _ (fun n _=>by
    rw [particleVolume_eq_volume]
    exact (compact_joint_energy_integrable _ (F (n+1)).smooth.continuous (F (n+1)).compact).const_mul _),
    Finset.sum_range_succ']
  simp_rw [integral_const_mul,physical_sector_graph_mass_exact,Nat.cast_succ,Nat.cast_zero,zero_mul,add_zero]
  rfl

theorem sector_test_kinetic_sum {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    integratedCoreKinetic K (sectorTestValues F)=∑ n∈Finset.range (K+1),∑ j:ι×Fin 3,‖(F n).graph.2 j‖^2 := by
  rw [integrated_core_kinetic_coordinates K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact)]
  unfold finiteFockEnergy coreElectronicPartial
  simp_rw [show ∀ (i:ι)(l:Fin 3), (∫ X,∑ n∈Finset.range (K+1),sectorEnergy
    (jointPartial (sectorTestValues F n) X (electronicDirection i (physBasis l))) ∂particleVolume ι)=
    ∑ n∈Finset.range (K+1),∫ X, sectorEnergy
    (jointPartial (sectorTestValues F n) X (electronicDirection i (physBasis l))) ∂particleVolume ι from
    fun i l=>integral_finset_sum _ (fun n _=>by
      rw [particleVolume_eq_volume]
      exact compact_joint_partial_energy_integrable _ (F n).smooth (F n).compact _)]
  unfold sectorTestValues
  have h (n:ℕ)(i:ι)(l:Fin 3): ‖(F n).graph.2 (i,l)‖^2= _ := physical_sector_graph_kinetic_exact (F n) (i,l)
  simp only [Prod.fst,Prod.snd] at h
  simp_rw [←h]
  calc
    _=∑ i:ι,∑ n∈Finset.range (K+1),∑ l:Fin 3,‖(F n).graph.2 (i,l)‖^2:=by
      apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
    _=∑ n∈Finset.range (K+1),∑ i:ι,∑ l:Fin 3,‖(F n).graph.2 (i,l)‖^2:=Finset.sum_comm
    _=_:=by simp_rw [←Finset.univ_product_univ,Finset.sum_product]

theorem sector_test_free_norm_sum {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    freePhysicalFormNormSq K (sectorTestValues F)=∑ n∈Finset.range (K+1), physicalSectorGraphNormSq (F n).graph := by
  unfold freePhysicalFormNormSq physicalSectorGraphNormSq
  rw [sector_test_kinetic_sum,sector_test_number_sum,sector_test_mass_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _;ring

theorem physical_fock_trunc_norm_sum {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n):
    physicalFockFormNormSq (physicalFockTruncatedGraph K F)=freePhysicalFormNormSq K (sectorTestValues (truncatePhysicalSectorTest K F)) := by
  rw [sector_test_free_norm_sum]
  simp_rw [truncate_physical_sector_graph]
  unfold physicalFockFormNormSq
  have hS:Summable (fun n=>physicalSectorGraphNormSq (physicalFockTruncatedGraph K F n)):=(physical_truncated_graph_in_domain K F).2
  rw [←hS.sum_add_tsum_nat_add (K+1)]
  have hz(n:ℕ):physicalSectorGraphNormSq (physicalFockTruncatedGraph K F (n+(K+1)))=0:=by
    unfold physicalFockTruncatedGraph
    rw [if_neg (by omega),physical_sector_graph_zero_normSq]
  simp_rw [hz]
  simp

end NeutralFrohlichFock
