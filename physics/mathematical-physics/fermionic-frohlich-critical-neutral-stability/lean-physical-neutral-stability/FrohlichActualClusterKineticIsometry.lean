import FrohlichActualClusterKinetic
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure κ n):=physical_sector_measure_haar n
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure (ι⊕κ) n):=physical_sector_measure_haar n

theorem actual_cluster_sector_kinetic (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    (∑j:(ι⊕κ)×Fin 3,‖(actualClusterSectorTest F G z).graph.2 j‖^2)=
      ((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ)*
      ((∑j:ι×Fin 3,‖F.graph.2 j‖^2)*‖G.graph.1‖^2+‖F.graph.1‖^2*(∑j:κ×Fin 3,‖G.graph.2 j‖^2)):=by
  have hJ(j:(ι⊕κ)×Fin 3):‖(actualClusterSectorTest F G z).graph.2 j‖^2=
      ∫p,‖(actualClusterSectorTest F G z).jet j p‖^2 ∂physicalSectorMeasure (ι⊕κ) (a+b):=by
    unfold PhysicalSectorTest.graph
    rw [lp_sq_norm_actual_integral]
  simp_rw [hJ]
  rw [←integral_finset_sum _ (fun j _=>((physical_sector_test_memLp (actualClusterSectorTest F G z)).2 j).integrable_norm_pow (by norm_num))]
  simp_rw [cluster_unscaled_kinetic_density F G z R S hR hS hd]
  rw [integral_const_mul]
  have H:=cluster_kinetic_density_integral F G z
  have hI(g:ClusterPermGroup ι κ a b):
      Integrable (fun p=>clusterKineticDensity F G z (physicalJointPerm g.1 g.2 p)) (physicalSectorMeasure (ι⊕κ) (a+b)):=by
    have H':Integrable ((clusterKineticDensity F G z)∘physicalJointPermEquiv g.1 g.2) (physicalSectorMeasure (ι⊕κ) (a+b)):=
      ((physical_joint_perm_preserving g.1 g.2).integrable_comp_emb (physicalJointPermEquiv g.1 g.2).measurableEmbedding).2 H.1
    change Integrable (fun p=>clusterKineticDensity F G z (physicalJointPermEquiv g.1 g.2 p)) (physicalSectorMeasure (ι⊕κ) (a+b)) at H'
    simpa only [physical_joint_perm_equiv_apply] using H'
  rw [integral_finset_sum _ (fun g _=>hI g)]
  have hEq(g:ClusterPermGroup ι κ a b):
      (∫p,clusterKineticDensity F G z (physicalJointPerm g.1 g.2 p) ∂physicalSectorMeasure (ι⊕κ) (a+b))=
      (∑j:ι×Fin 3,‖F.graph.2 j‖^2)*‖G.graph.1‖^2+‖F.graph.1‖^2*(∑j:κ×Fin 3,‖G.graph.2 j‖^2):=by
    simp_rw [←physical_joint_perm_equiv_apply]
    rw [(physical_joint_perm_preserving g.1 g.2).integral_comp (physicalJointPermEquiv g.1 g.2).measurableEmbedding,H.2]
  simp_rw [hEq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem actual_normalized_cluster_sector_kinetic (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    (∑j:(ι⊕κ)×Fin 3,‖(actualNormalizedClusterSectorTest F G z).graph.2 j‖^2)=
      (∑j:ι×Fin 3,‖F.graph.2 j‖^2)*‖G.graph.1‖^2+‖F.graph.1‖^2*(∑j:κ×Fin 3,‖G.graph.2 j‖^2):=by
  have H(j:(ι⊕κ)×Fin 3):‖(actualNormalizedClusterSectorTest F G z).graph.2 j‖^2=
      (clusterNormalization ι κ a b)^2*‖(actualClusterSectorTest F G z).graph.2 j‖^2:=by
    unfold actualNormalizedClusterSectorTest
    rw [complex_physical_scale_graph]
    change ‖(clusterNormalization ι κ a b:ℂ)•(actualClusterSectorTest F G z).graph.2 j‖^2=_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [H,←Finset.mul_sum]
  rw [actual_cluster_sector_kinetic F G z R S hR hS hd]
  have hc:0<((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ):=
    mul_pos (by exact_mod_cast (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b))) (by exact_mod_cast Fintype.card_pos (α:=ClusterPermGroup ι κ a b))
  unfold clusterNormalization
  rw [inv_pow,Real.sq_sqrt hc.le]
  have hn:((clusterBlocks ι κ a b).card:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b)))
  field_simp [hn]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_sector_kinetic
#print axioms NeutralFrohlichFock.actual_normalized_cluster_sector_kinetic
