import FrohlichActualClusterFieldSum
/-! The two actual occupation terms have the checked full-field
inverse-square cross error, expressed in the original graph masses
and original adjacent density integrals. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q k:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

def actualSectorFieldL1 {I:Type*}[Fintype I][DecidableEq I]
    (F:PhysicalSectorTest I q k)(V:PhysicalSectorTest I q (k+1)):ℝ:=
  2*Real.sqrt ((k:ℝ)+1)*(∫p,‖sectDensityJoint F.value V.value p‖ ∂(particleVolume I).prod volume)

def clusterRemoteFieldConstant (I:Type*)[Fintype I](z:PhysSpace)(R S:ℝ):ℝ:=
  (Fintype.card I:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*(‖z‖-R-S)^(-2:ℤ))

theorem actual_sector_field_L1_nonneg {I:Type*}[Fintype I][DecidableEq I]
    (F:PhysicalSectorTest I q k)(V:PhysicalSectorTest I q (k+1)):
    0≤actualSectorFieldL1 F V:=by
  unfold actualSectorFieldL1
  exact mul_nonneg (by positivity) (integral_nonneg (fun p=>norm_nonneg _))

theorem cluster_marginal_mass_abs {I:Type*}[Fintype I][DecidableEq I]
    (F:PhysicalSectorTest I q k):
    (∫X,‖sectorEnergy (fun t=>F.value (X,t))‖ ∂particleVolume I)=‖F.graph.1‖^2:=by
  have H(X:I→PhysSpace):0≤sectorEnergy (fun t=>F.value (X,t)):=integral_nonneg (fun _=>sq_nonneg _)
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (H _)]
  exact cluster_sector_marginal_mass F

theorem cluster_occupation_left_bound_canonical (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(a b:ℕ):
    ‖clusterOccupationField F G z (⟨a,by omega⟩:Fin (a+b+1)) (⟨a+1,by omega⟩:Fin (a+b+2))-
      actualSectorFieldExpectation (F a) (F (a+1))*‖(G b).graph.1‖^2‖≤
      clusterRemoteFieldConstant κ z R S*(actualSectorFieldL1 (F a) (F (a+1))*‖(G b).graph.1‖^2):=by
  have H:=cluster_left_adjacent_field_decay (F a) (F (a+1)) (G b) z R S (hR _) (hR _) (hS _) hd
  rw [cluster_marginal_mass_abs] at H
  have hD:sectDensityJoint (clusterPartitionTest (k:=a+b) F G z ⟨a,by omega⟩).value
      (clusterPartitionTest (k:=a+b+1) F G z ⟨a+1,by omega⟩).value=
      fun p=>actualClusterLeftAdjacentDensity (F a) (F (a+1)) (G b) z p.1 p.2:=by
    funext p
    unfold sectDensityJoint sectorFieldDensity actualClusterLeftAdjacentDensity
    exact integral_congr_ae (Eventually.of_forall (fun t=>cluster_occupation_left_canonical F G z a b (p.1,t) p.2))
  unfold clusterOccupationField actualSectorFieldExpectation actualSectorFieldL1 clusterRemoteFieldConstant
  rw [hD,Nat.cast_add]
  convert mul_le_mul_of_nonneg_left H (by norm_num:0≤(2:ℝ)) using 1
  · conv_rhs => rw [←show ‖(2:ℝ)‖=2 by norm_num,←norm_mul]
    congr 1
    ring
  · ring

theorem cluster_occupation_right_bound_canonical (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(a b:ℕ):
    ‖clusterOccupationField F G z (⟨a,by omega⟩:Fin (a+b+1)) (⟨a,by omega⟩:Fin (a+b+2))-
      ‖(F a).graph.1‖^2*actualSectorFieldExpectation (G b) (G (b+1))‖≤
      clusterRemoteFieldConstant ι z R S*(‖(F a).graph.1‖^2*actualSectorFieldL1 (G b) (G (b+1))):=by
  have H:=cluster_right_adjacent_field_decay (F a) (G b) (G (b+1)) z R S (hR _) (hS _) (hS _) hd
  rw [cluster_marginal_mass_abs] at H
  have hD:sectDensityJoint (clusterPartitionTest (k:=a+b) F G z ⟨a,by omega⟩).value
      (clusterPartitionTest (k:=a+b+1) F G z ⟨a,by omega⟩).value=
      fun p=>actualClusterRightAdjacentDensity (F a) (G b) (G (b+1)) z p.1 p.2:=by
    funext p
    unfold sectDensityJoint sectorFieldDensity actualClusterRightAdjacentDensity
    exact integral_congr_ae (Eventually.of_forall (fun t=>cluster_occupation_right_canonical F G z a b (p.1,t) p.2))
  unfold clusterOccupationField actualSectorFieldExpectation actualSectorFieldL1 clusterRemoteFieldConstant
  rw [hD,Nat.cast_add]
  convert mul_le_mul_of_nonneg_left H (by norm_num:0≤(2:ℝ)) using 1
  · conv_rhs => rw [←show ‖(2:ℝ)‖=2 by norm_num,←norm_mul]
    congr 1
    ring
  · ring

theorem cluster_occupation_left_bound (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(t:Fin (k+1)):
    ‖clusterOccupationField F G z t t.succ-
      actualSectorFieldExpectation (F t.val) (F (t.val+1))*‖(G (k-t.val)).graph.1‖^2‖≤
      clusterRemoteFieldConstant κ z R S*(actualSectorFieldL1 (F t.val) (F (t.val+1))*‖(G (k-t.val)).graph.1‖^2):=by
  rcases t with ⟨a,ha⟩
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  have H:=cluster_occupation_left_bound_canonical F G z R S hR hS hd a b
  simp only [Fin.val_mk]
  rw [show a+b-a=b by omega]
  exact H

theorem cluster_occupation_right_bound (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S)(t:Fin (k+1)):
    ‖clusterOccupationField F G z t t.castSucc-
      ‖(F t.val).graph.1‖^2*actualSectorFieldExpectation (G (k-t.val)) (G (k-t.val+1))‖≤
      clusterRemoteFieldConstant ι z R S*(‖(F t.val).graph.1‖^2*actualSectorFieldL1 (G (k-t.val)) (G (k-t.val+1))):=by
  rcases t with ⟨a,ha⟩
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  have H:=cluster_occupation_right_bound_canonical F G z R S hR hS hd a b
  simp only [Fin.val_mk]
  rw [show a+b-a=b by omega]
  exact H

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_occupation_left_bound
#print axioms NeutralFrohlichFock.cluster_occupation_right_bound
