import FrohlichActualClusterRemoteField
/-! The complete fixed adjacent-sector field bridge: the original
intra-cluster field times spectator mass, with uniform inverse-square
separation error, for the normalized physical electron-phonon product. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

theorem cluster_left_adjacent_field_decay (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S):
    ‖Real.sqrt ((a:ℝ)+b+1)*clusterVertexIntegral (fun p=>actualClusterLeftAdjacentDensity F V G z p.1 p.2)-
      Real.sqrt ((a:ℝ)+1)*clusterVertexIntegral (sectDensityJoint F.value V.value)*‖G.graph.1‖^2‖≤
      Real.sqrt ((a:ℝ)+1)*((Fintype.card κ:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*(‖z‖-R-S)^(-2:ℤ))*
      ((∫p,‖sectDensityJoint F.value V.value p‖ ∂(particleVolume ι).prod volume)*
       (∫X,‖sectorEnergy (fun t=>G.value (X,t))‖ ∂particleVolume κ))):=by
  rw [actual_cluster_left_adjacent_field F V G z R S hF hV hG hd,cluster_left_field_intra_exact F V G z]
  rw [show Real.sqrt ((a:ℝ)+1)*(clusterVertexIntegral (sectDensityJoint F.value V.value)*‖G.graph.1‖^2+
      clusterVertexRight (fun p=>clusterLeftPhononFactor F V G z p.1 p.2))-
      Real.sqrt ((a:ℝ)+1)*clusterVertexIntegral (sectDensityJoint F.value V.value)*‖G.graph.1‖^2=
      Real.sqrt ((a:ℝ)+1)*clusterVertexRight (fun p=>clusterLeftPhononFactor F V G z p.1 p.2) by ring]
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have H:=cluster_left_remote_bound F V G z R S hV hG hd
  have hD:=actual_sector_joint_density_C1 F.value V.value F.smooth V.smooth V.compact
  have hM:=actual_sector_mass_C1 G.value G.smooth G.compact
  have hL:=cluster_left_factor_L1 (sectDensityJoint F.value V.value) (fun X=>sectorEnergy (fun t=>G.value (X,t))) z hD.1 hD.2.1 hM.1 hM.2.1
  change (∫p,‖clusterLeftPhononFactor F V G z p.1 p.2‖ ∂(particleVolume (ι⊕κ)).prod volume)=_ at hL
  rwa [hL] at H

theorem cluster_right_adjacent_field_decay (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)
    (V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S):
    ‖Real.sqrt ((a:ℝ)+b+1)*clusterVertexIntegral (fun p=>actualClusterRightAdjacentDensity F G V z p.1 p.2)-
      Real.sqrt ((b:ℝ)+1)*(‖F.graph.1‖^2*clusterVertexIntegral (sectDensityJoint G.value V.value))‖≤
      Real.sqrt ((b:ℝ)+1)*((Fintype.card ι:ℝ)*((Real.pi*Real.sqrt Real.pi)⁻¹*(‖z‖-R-S)^(-2:ℤ))*
      ((∫X,‖sectorEnergy (fun t=>F.value (X,t))‖ ∂particleVolume ι)*
       (∫p,‖sectDensityJoint G.value V.value p‖ ∂(particleVolume κ).prod volume))):=by
  rw [actual_cluster_right_adjacent_field F G V z R S hF hG hV hd,cluster_right_field_intra_exact F G V z]
  rw [show Real.sqrt ((b:ℝ)+1)*(clusterVertexLeft (fun p=>clusterRightPhononFactor F G V z p.1 p.2)+
      ‖F.graph.1‖^2*clusterVertexIntegral (sectDensityJoint G.value V.value))-
      Real.sqrt ((b:ℝ)+1)*(‖F.graph.1‖^2*clusterVertexIntegral (sectDensityJoint G.value V.value))=
      Real.sqrt ((b:ℝ)+1)*clusterVertexLeft (fun p=>clusterRightPhononFactor F G V z p.1 p.2) by ring]
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have H:=cluster_right_remote_bound F G V z R S hF hV hd
  have hD:=actual_sector_joint_density_C1 G.value V.value G.smooth V.smooth V.compact
  have hM:=actual_sector_mass_C1 F.value F.smooth F.compact
  have hL:=cluster_right_factor_L1 (fun X=>sectorEnergy (fun t=>F.value (X,t))) (sectDensityJoint G.value V.value) z hM.1 hM.2.1 hD.1 hD.2.1
  change (∫p,‖clusterRightPhononFactor F G V z p.1 p.2‖ ∂(particleVolume (ι⊕κ)).prod volume)=_ at hL
  rwa [hL] at H
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_left_adjacent_field_decay
#print axioms NeutralFrohlichFock.cluster_right_adjacent_field_decay
