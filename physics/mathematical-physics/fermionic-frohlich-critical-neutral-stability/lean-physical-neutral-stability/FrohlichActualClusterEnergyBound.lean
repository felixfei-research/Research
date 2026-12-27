import FrohlichActualClusterCutoff
/-! The actual original closed physical energy of the separated finite
trial obeys the cluster upper bound. The two errors are inverse distance
and inverse distance squared, with constants independent of translation. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q:ℕ}

def actualClosedCoreEnergy {I:Type*}[Fintype I][DecidableEq I]
    (K:ℕ)(F:∀n,PhysicalSectorTest I q n)(α:ℝ)(hα:0≤α):ℝ:=
  physicalClosedOriginalForm (physicalFockTruncatedGraph K F) (physical_truncated_graph_in_domain K F) α hα

theorem actual_cluster_closed_core_bound (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n<K,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n<L,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(α:ℝ)(hα:0≤α):
    let H:=actualClusterFiniteFockTest K L F G z
    actualCoreMass (K+L) H=actualCoreMass K F*actualCoreMass L G ∧
    actualClosedCoreEnergy (K+L) H α hα≤
      actualClosedCoreEnergy K F α hα*actualCoreMass L G+
      actualCoreMass K F*actualClosedCoreEnergy L G α hα+
      α*clusterCrossConstant ι κ z R S*(actualCoreMass K F*actualCoreMass L G)+
      Real.sqrt α*(clusterRemoteFieldConstant κ z R S*(actualFiniteFieldL1 K F*actualCoreMass L G)+
        clusterRemoteFieldConstant ι z R S*(actualCoreMass K F*actualFiniteFieldL1 L G)):=by
  intro H
  have hM:=actual_cluster_finite_fock_mass_and_number K L F G z R S hR hS hd
  have hK:=actual_cluster_finite_fock_kinetic K L F G z R S hR hS hd
  have hR0:=actual_cluster_finite_fock_repulsion_upper K L F G z R S hR hS hd
  have hF:=actual_cluster_finite_fock_field_bound K L F G z R S hR hS hd
  have hMass:actualCoreMass (K+L) H=actualCoreMass K F*actualCoreMass L G:=hM.1
  have hNumber:actualCoreNumber (K+L) H=actualCoreNumber K F*actualCoreMass L G+actualCoreMass K F*actualCoreNumber L G:=hM.2
  have hKinetic:actualCoreKinetic (K+L) H=actualCoreKinetic K F*actualCoreMass L G+actualCoreMass K F*actualCoreKinetic L G:=hK
  have hRep:actualCoreRepulsion (K+L) H≤actualCoreRepulsion K F*actualCoreMass L G+actualCoreMass K F*actualCoreRepulsion L G+
      clusterCrossConstant ι κ z R S*(actualCoreMass K F*actualCoreMass L G):=hR0
  rw [←actual_cluster_finite_field_exact_cutoff] at hF
  have hField:actualFiniteField (K+L) H≤actualFiniteField K F*actualCoreMass L G+
      actualCoreMass K F*actualFiniteField L G+
      clusterRemoteFieldConstant κ z R S*(actualFiniteFieldL1 K F*actualCoreMass L G)+
      clusterRemoteFieldConstant ι z R S*(actualCoreMass K F*actualFiniteFieldL1 L G):=by
    have hF0:actualFiniteField (K+L) H-(actualFiniteField K F*actualCoreMass L G+
        actualCoreMass K F*actualFiniteField L G)≤
        clusterRemoteFieldConstant κ z R S*(actualFiniteFieldL1 K F*actualCoreMass L G)+
        clusterRemoteFieldConstant ι z R S*(actualCoreMass K F*actualFiniteFieldL1 L G):=
      le_trans (le_abs_self _) hF
    linarith only [hF0]
  refine ⟨hMass,?_⟩
  unfold actualClosedCoreEnergy
  rw [actual_closed_core_energy_exact,actual_closed_core_energy_exact,actual_closed_core_energy_exact,hKinetic,hNumber]
  have hR':=mul_le_mul_of_nonneg_left hRep hα
  have hF':=mul_le_mul_of_nonneg_left hField (Real.sqrt_nonneg α)
  nlinarith only [hR',hF']

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_closed_core_bound
