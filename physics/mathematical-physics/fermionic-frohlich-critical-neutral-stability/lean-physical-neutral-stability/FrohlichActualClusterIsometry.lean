import FrohlichActualClusterMassOrbit
import FrohlichActualClusterChart

/-! Actual separated cluster isometry for arbitrary finite electron
counts and arbitrary pair of boson-sector counts. All wavefunctions
are in the original spin-valued L² spaces. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower LondonOperator NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure κ n):=physical_sector_measure_haar n
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure (ι⊕κ) n):=physical_sector_measure_haar n
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor κ q):=InnerProductSpace.rclikeToReal ℂ _
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

def actualClusterLabeledMass (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b)):ℝ:=
  ∑s:(ι⊕κ)→Fin q,‖actualClusterLabeled F G z p s‖^2

theorem cluster_labeled_mass_factor (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b)):
    actualClusterLabeledMass F G z p=‖F.value (clusterLeftPoint p)‖^2*‖G.value (clusterRightPoint z p)‖^2:=by
  let e:=Equiv.sumArrowEquivProdArrow ι κ (Fin q)
  unfold actualClusterLabeledMass
  rw [←Equiv.sum_comp e.symm (fun s=>‖actualClusterLabeled F G z p s‖^2)]
  rw [Fintype.sum_prod_type,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change ‖F.value (clusterLeftPoint p) s * G.value (clusterRightPoint z p) t‖^2=_
  rw [norm_mul,mul_pow]

theorem cluster_labeled_mass_integral (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    Integrable (actualClusterLabeledMass F G z) (physicalSectorMeasure (ι⊕κ) (a+b))∧
      (∫p,actualClusterLabeledMass F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b))=‖F.graph.1‖^2*‖G.graph.1‖^2:=by
  let f:=fun p:PhysicalJointSpace ι a=>‖F.value p‖^2
  let g:=fun p:PhysicalJointSpace κ b=>‖G.value p‖^2
  have hf:Integrable f (physicalSectorMeasure ι a):=(physical_sector_test_memLp F).1.integrable_norm_pow (by norm_num)
  have hg:Integrable g (physicalSectorMeasure κ b):=(physical_sector_test_memLp G).1.integrable_norm_pow (by norm_num)
  let e:=clusterJointChart (ι:=ι) (κ:=κ) (a:=a) (b:=b) z
  have H:actualClusterLabeledMass F G z=(fun w:PhysicalJointSpace ι a×PhysicalJointSpace κ b=>f w.1*g w.2)∘e:=by
    funext p
    rw [Function.comp_apply,show e p=(clusterLeftPoint p,clusterRightPoint z p) from cluster_joint_chart_apply z p]
    exact cluster_labeled_mass_factor F G z p
  have hE:MeasurePreserving e (physicalSectorMeasure (ι⊕κ) (a+b)) ((physicalSectorMeasure ι a).prod (physicalSectorMeasure κ b)):=cluster_joint_chart_preserving z
  rw [H]
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).2 (hf.mul_prod hg),?_⟩
  change (∫p, f (e p).1*g (e p).2 ∂physicalSectorMeasure (ι⊕κ) (a+b))=_
  rw [hE.integral_comp e.measurableEmbedding (fun w=>f w.1*g w.2),integral_prod_mul]
  unfold f g PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral,lp_sq_norm_actual_integral]

theorem cluster_labeled_mass_spin_perm (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(π:Equiv.Perm (ι⊕κ)):
    (∑s:(ι⊕κ)→Fin q,‖actualClusterLabeled F G z p (s∘π)‖^2)=actualClusterLabeledMass F G z p:=by
  exact Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin q))) (fun s=>‖actualClusterLabeled F G z p s‖^2)

theorem actual_cluster_wave_normSq_pointwise (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b)):
    ‖actualClusterWave F G z p‖^2=((clusterBlocks ι κ a b).card:ℝ)*
      ∑g:ClusterPermGroup ι κ a b,actualClusterLabeledMass F G z (physicalJointPerm g.1 g.2 p):=by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [actual_cluster_wave_pointwise_mass F G z R S hR hS hd]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact cluster_labeled_mass_spin_perm F G z _ g.1

theorem actual_cluster_sector_mass (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    ‖(actualClusterSectorTest F G z).graph.1‖^2=
      ((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ)*
      (‖F.graph.1‖^2*‖G.graph.1‖^2):=by
  unfold PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral]
  change (∫p,‖actualClusterWave F G z p‖^2 ∂physicalSectorMeasure (ι⊕κ) (a+b))=_
  simp_rw [actual_cluster_wave_normSq_pointwise F G z R S hR hS hd]
  rw [integral_const_mul]
  have H:=cluster_labeled_mass_integral F G z
  have hI(g:ClusterPermGroup ι κ a b):
      Integrable (fun p=>actualClusterLabeledMass F G z (physicalJointPerm g.1 g.2 p)) (physicalSectorMeasure (ι⊕κ) (a+b)):=by
    have H':Integrable ((actualClusterLabeledMass F G z)∘physicalJointPermEquiv g.1 g.2) (physicalSectorMeasure (ι⊕κ) (a+b)):=
      ((physical_joint_perm_preserving g.1 g.2).integrable_comp_emb (physicalJointPermEquiv g.1 g.2).measurableEmbedding).2 H.1
    change Integrable (fun p=>actualClusterLabeledMass F G z (physicalJointPermEquiv g.1 g.2 p)) (physicalSectorMeasure (ι⊕κ) (a+b)) at H'
    simpa only [physical_joint_perm_equiv_apply] using H'
  rw [integral_finset_sum _ (fun g _=>hI g)]
  have hEq(g:ClusterPermGroup ι κ a b):
      (∫p,actualClusterLabeledMass F G z (physicalJointPerm g.1 g.2 p) ∂physicalSectorMeasure (ι⊕κ) (a+b))
        =‖F.graph.1‖^2*‖G.graph.1‖^2:=by
    simp_rw [←physical_joint_perm_equiv_apply]
    rw [(physical_joint_perm_preserving g.1 g.2).integral_comp (physicalJointPermEquiv g.1 g.2).measurableEmbedding,H.2]
  simp_rw [hEq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ((clusterBlocks ι κ a b).card:ℝ)*((Fintype.card (ClusterPermGroup ι κ a b):ℝ)*(‖F.graph.1‖^2*‖G.graph.1‖^2))=_
  change _=((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ)*(‖F.graph.1‖^2*‖G.graph.1‖^2)
  ring

def clusterNormalization (ι κ:Type*)[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ](a b:ℕ):ℝ:=
  (Real.sqrt (((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ)))⁻¹

def actualNormalizedClusterSectorTest (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    PhysicalSectorTest (ι⊕κ) q (a+b):=
  complexPhysicalScaleTest (clusterNormalization ι κ a b:ℂ) (actualClusterSectorTest F G z)

theorem actual_normalized_cluster_sector_isometry (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    ‖(actualNormalizedClusterSectorTest F G z).graph.1‖^2=‖F.graph.1‖^2*‖G.graph.1‖^2:=by
  unfold actualNormalizedClusterSectorTest
  rw [complex_physical_scale_graph]
  change ‖(clusterNormalization ι κ a b:ℂ)•(actualClusterSectorTest F G z).graph.1‖^2=_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    actual_cluster_sector_mass F G z R S hR hS hd]
  have hc:0<((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ):=
    mul_pos (by exact_mod_cast (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b))) (by exact_mod_cast Fintype.card_pos (α:=ClusterPermGroup ι κ a b))
  unfold clusterNormalization
  rw [inv_pow,Real.sq_sqrt hc.le]
  have hn:((clusterBlocks ι κ a b).card:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b)))
  field_simp [hn]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_labeled_mass_integral
#print axioms NeutralFrohlichFock.actual_normalized_cluster_sector_isometry
