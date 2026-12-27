import FrohlichActualClusterAdjacentPair
/-! Exact normalized adjacent physical pairing with the annihilation
coefficient, before integration over the original labels. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

theorem actual_cluster_left_normalized_pair (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y‖≤R):
    Real.sqrt ((a:ℝ)+b+1)*inner ℝ ((actualNormalizedClusterSectorTest F G z).value p)
      ((actualNormalizedClusterSectorTest V G z).value (clusterLeftInsertPoint p y))=
      (Real.sqrt ((a:ℝ)+1)/(Fintype.card (ClusterPermGroup ι κ a b):ℝ))*
        ∑g:ClusterPermGroup ι κ a b,clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 p) y:=by
  change Real.sqrt ((a:ℝ)+b+1)*inner ℝ (clusterNormalization ι κ a b • actualClusterWave F G z p)
    (clusterNormalization ι κ (a+1) b • actualClusterWave V G z (clusterLeftInsertPoint p y))=_
  rw [real_inner_smul_left,real_inner_smul_right,actual_cluster_left_pair_density F V G z R S hF hV hG hd p y hy]
  have H:=cluster_left_field_coefficient (ι:=ι) (κ:=κ) (a:=a) (b:=b)
  have hN:(Fintype.card (ClusterPermGroup ι κ a b):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=ClusterPermGroup ι κ a b)).ne'
  field_simp [hN]
  linear_combination H*(∑g:ClusterPermGroup ι κ a b,clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 p) y)

theorem actual_cluster_right_normalized_pair (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y-z‖≤S):
    Real.sqrt ((a:ℝ)+b+1)*inner ℝ ((actualNormalizedClusterSectorTest F G z).value p)
      ((actualNormalizedClusterSectorTest F V z).value (clusterRightInsertPoint p y))=
      (Real.sqrt ((b:ℝ)+1)/(Fintype.card (ClusterPermGroup ι κ a b):ℝ))*
        ∑g:ClusterPermGroup ι κ a b,clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 p) y:=by
  change Real.sqrt ((a:ℝ)+b+1)*inner ℝ (clusterNormalization ι κ a b • actualClusterWave F G z p)
    (clusterNormalization ι κ a (b+1) • actualClusterWave F V z (clusterRightInsertPoint p y))=_
  rw [real_inner_smul_left,real_inner_smul_right,actual_cluster_right_pair_density F G V z R S hF hG hV hd p y hy]
  have H:=cluster_right_field_coefficient (ι:=ι) (κ:=κ) (a:=a) (b:=b)
  have hN:(Fintype.card (ClusterPermGroup ι κ a b):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=ClusterPermGroup ι κ a b)).ne'
  field_simp [hN]
  linear_combination H*(∑g:ClusterPermGroup ι κ a b,clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 p) y)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_left_normalized_pair
#print axioms NeutralFrohlichFock.actual_cluster_right_normalized_pair
