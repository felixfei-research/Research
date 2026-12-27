import FrohlichActualClusterFiniteField
import FrohlichActualClusterFiniteRepulsion
/-! The full finite sums are the original physical closed form and
physical graph mass, including zero endpoint and one-electron cases. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {I:Type*}[Fintype I][DecidableEq I]{q:ℕ}
local instance :InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

theorem actual_core_field_sum (K:ℕ)(F:∀n,PhysicalSectorTest I q n):
    integratedPhysicalField K (sectorTestValues F)=
      ∑n∈Finset.range K,actualSectorFieldExpectation (F n) (F (n+1)):=by
  let φ:=fun n=>sectDensityJoint (F n).value (F (n+1)).value
  have h(n:ℕ):ContDiff ℝ 1 (φ n)∧HasCompactSupport (φ n):=by
    have H:=actual_sector_joint_density_C1 (F n).value (F (n+1)).value (F n).smooth (F (n+1)).smooth (F (n+1)).compact
    exact ⟨H.1,H.2.1⟩
  change clusterVertexIntegral (finiteDensityJoint K (sectorTestValues F))=_
  have H:finiteDensityJoint K (sectorTestValues F)=
      fun p=>∑n∈Finset.range K, (2*Real.sqrt ((n:ℝ)+1))*φ n p:=by
    funext p
    unfold finiteDensityJoint finiteFieldDensity
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold φ sectDensityJoint sectorTestValues
    ring
  rw [H]
  unfold clusterVertexIntegral
  have HH(X:I→PhysSpace)(i:I):
      (∫y,physicalCoulombField (X i) y*(∑n∈Finset.range K,(2*Real.sqrt ((n:ℝ)+1))*φ n (X,y)))=
      ∑n∈Finset.range K,(2*Real.sqrt ((n:ℝ)+1))*(∫y,physicalCoulombField (X i) y*φ n (X,y)):=by
    simp_rw [Finset.mul_sum]
    have he(n:ℕ)(y:PhysSpace):physicalCoulombField (X i) y*((2*Real.sqrt ((n:ℝ)+1))*φ n (X,y))=
        (2*Real.sqrt ((n:ℝ)+1))*(physicalCoulombField (X i) y*φ n (X,y)):=by ring
    simp_rw [he]
    rw [integral_finset_sum _ (fun n _=>(cluster_coulomb_slice_integrable (φ n) (h n).1 (h n).2 X i).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [HH]
  have HC(X:I→PhysSpace):(∑i:I,∑n∈Finset.range K,(2*Real.sqrt ((n:ℝ)+1))*(∫y,physicalCoulombField (X i) y*φ n (X,y)))=
      ∑n∈Finset.range K,(2*Real.sqrt ((n:ℝ)+1))*(∑i:I,∫y,physicalCoulombField (X i) y*φ n (X,y)):=by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  simp_rw [HC]
  rw [integral_finset_sum _ (fun n _=>(integrable_finset_sum _ (fun i _=>
    fixed_any_particle_coulomb_expectation_integrable (φ n) (h n).1 (h n).2 i)).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

theorem actual_core_repulsion_sum (K:ℕ)(F:∀n,PhysicalSectorTest I q n):
    integratedCoreRepulsion K (sectorTestValues F)=∑n∈Finset.range (K+1),actualSectorRepulsion (F n):=by
  by_cases h:Nontrivial I
  · letI:=h
    have H:=fock_integrated_repulsion_sum K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact)
    change integratedCoreRepulsion K (sectorTestValues F)=_ at H
    rw [H]
    apply Finset.sum_congr rfl
    intro n _
    exact (actual_sector_repulsion_original (F n)).symm
  · letI:Subsingleton I:=not_nontrivial_iff_subsingleton.mp h
    have H(X:I→PhysSpace):repulsionWeight X=0:=single_electron_repulsion_zero X
    unfold integratedCoreRepulsion actualSectorRepulsion
    simp [H]

theorem actual_core_original_energy_sum (K:ℕ)(F:∀n,PhysicalSectorTest I q n)(α:ℝ):
    integratedOriginalForm K (sectorTestValues F) α=
      (∑n∈Finset.range (K+1),∑j:I×Fin 3,‖(F n).graph.2 j‖^2)+
      (∑n∈Finset.range (K+1),(n:ℝ)*‖(F n).graph.1‖^2)+
      Real.sqrt α*(∑n∈Finset.range K,actualSectorFieldExpectation (F n) (F (n+1)))+
      α*(∑n∈Finset.range (K+1),actualSectorRepulsion (F n)):=by
  by_cases h:Nontrivial I
  · letI:=h
    rw [integrated_original_core_split K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact),
      sector_test_kinetic_sum,sector_test_number_sum,actual_core_field_sum,actual_core_repulsion_sum]
  · letI:Subsingleton I:=not_nontrivial_iff_subsingleton.mp h
    unfold integratedOriginalForm
    rw [one_electron_form_integral K (sectorTestValues F) (fun n _=>(F n).smooth) (fun n _=>(F n).compact),
      sector_test_kinetic_sum,sector_test_number_sum,actual_core_field_sum]
    have H(n:ℕ):actualSectorRepulsion (F n)=0:=by
      unfold actualSectorRepulsion
      simp [show ∀X:I→PhysSpace,repulsionWeight X=0 from single_electron_repulsion_zero]
    simp [H]

def actualCoreMass (K:ℕ)(F:∀n,PhysicalSectorTest I q n):ℝ:=∑n∈Finset.range K,‖(F n).graph.1‖^2

def actualCoreKinetic (K:ℕ)(F:∀n,PhysicalSectorTest I q n):ℝ:=∑n∈Finset.range K,∑j:I×Fin 3,‖(F n).graph.2 j‖^2

def actualCoreNumber (K:ℕ)(F:∀n,PhysicalSectorTest I q n):ℝ:=∑n∈Finset.range K,(n:ℝ)*‖(F n).graph.1‖^2

def actualCoreRepulsion (K:ℕ)(F:∀n,PhysicalSectorTest I q n):ℝ:=∑n∈Finset.range K,actualSectorRepulsion (F n)

theorem actual_core_mass_exact (K:ℕ)(F:∀n,PhysicalSectorTest I q n):
    physicalFockGraphMass (physicalFockTruncatedGraph K F)=actualCoreMass K F:=by
  rw [graph_mass_trunc_exact,sector_test_mass_sum,Finset.sum_range_succ,cluster_truncate_test_mass_zero K F K le_rfl,add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  simp [truncatePhysicalSectorTest,Finset.mem_range.mp hn]

theorem actual_closed_core_energy_exact (K:ℕ)(F:∀n,PhysicalSectorTest I q n)(α:ℝ)(hα:0≤α):
    physicalClosedOriginalForm (physicalFockTruncatedGraph K F) (physical_truncated_graph_in_domain K F) α hα=
      actualCoreKinetic K F+actualCoreNumber K F+Real.sqrt α*actualFiniteField K F+α*actualCoreRepulsion K F:=by
  rw [physical_closed_original_agrees_core,actual_core_original_energy_sum]
  have hK:(∑n∈Finset.range (K+1),∑j:I×Fin 3,‖(truncatePhysicalSectorTest K F n).graph.2 j‖^2)=actualCoreKinetic K F:=by
    rw [Finset.sum_range_succ,cluster_truncate_test_kinetic_zero K F K le_rfl,add_zero]
    apply Finset.sum_congr rfl;intro n hn;simp [truncatePhysicalSectorTest,Finset.mem_range.mp hn]
  have hN:(∑n∈Finset.range (K+1),(n:ℝ)*‖(truncatePhysicalSectorTest K F n).graph.1‖^2)=actualCoreNumber K F:=by
    rw [Finset.sum_range_succ,cluster_truncate_test_mass_zero K F K le_rfl,mul_zero,add_zero]
    apply Finset.sum_congr rfl;intro n hn;simp [truncatePhysicalSectorTest,Finset.mem_range.mp hn]
  have hR:(∑n∈Finset.range (K+1),actualSectorRepulsion (truncatePhysicalSectorTest K F n))=actualCoreRepulsion K F:=by
    rw [Finset.sum_range_succ,cluster_truncate_repulsion_zero K F K le_rfl,add_zero]
    apply Finset.sum_congr rfl;intro n hn;simp [truncatePhysicalSectorTest,Finset.mem_range.mp hn]
  rw [hK,hN,hR]
  rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_core_original_energy_sum
#print axioms NeutralFrohlichFock.actual_core_mass_exact
#print axioms NeutralFrohlichFock.actual_closed_core_energy_exact
