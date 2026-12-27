import FrohlichActualClusterRepulsionIntegral
/-! Exact intra-cluster repulsion and actual separated cross repulsion
on a normalized physical sector product. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure κ n):=physical_sector_measure_haar n
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure (ι⊕κ) n):=physical_sector_measure_haar n

def clusterRawRepulsion (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b)):ℝ:=
  repulsionWeight p.1*actualClusterLabeledMass F G z p

def clusterCrossRepulsionDensity (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b)):ℝ:=
  actualClusterCrossRepulsion (p.1∘Sum.inl) (fun j:κ=>p.1 (Sum.inr j)-z) z * actualClusterLabeledMass F G z p

theorem cluster_cross_repulsion_density_bound (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b)):
    0≤clusterCrossRepulsionDensity F G z p∧
    clusterCrossRepulsionDensity F G z p≤
      (2*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*(‖z‖-R-S)⁻¹)*actualClusterLabeledMass F G z p:=by
  by_cases h:actualClusterLabeledMass F G z p=0
  · simp [clusterCrossRepulsionDensity,h]
  · have H:∃s,actualClusterLabeled F G z p s≠0:=by
      by_contra! H;apply h;simp [actualClusterLabeledMass,H]
    obtain ⟨s,hs⟩:=H
    obtain ⟨hL,hR',_,_⟩:=cluster_labeled_support F G z R S hR hS p s hs
    obtain ⟨h₁,h₂⟩:=actual_cluster_cross_repulsion_bound (p.1∘Sum.inl) (fun j:κ=>p.1 (Sum.inr j)-z) z R S hL hR' hd
    have hm:0≤actualClusterLabeledMass F G z p:=by simp [actualClusterLabeledMass];positivity
    exact ⟨mul_nonneg h₁ hm,mul_le_mul_of_nonneg_right h₂ hm⟩

theorem cluster_cross_repulsion_density_integrable (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    Integrable (clusterCrossRepulsionDensity F G z) (physicalSectorMeasure (ι⊕κ) (a+b)):=by
  have hI:=(cluster_labeled_mass_integral F G z).1.const_mul
    (2*(Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*(‖z‖-R-S)⁻¹)
  apply hI.mono'
  · apply AEStronglyMeasurable.mul _ (cluster_labeled_mass_integral F G z).1.aestronglyMeasurable
    unfold actualClusterCrossRepulsion
    apply Measurable.aestronglyMeasurable
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact ((continuous_apply (Sum.inl i)).comp continuous_fst).dist
      (continuous_const.add (((continuous_apply (Sum.inr j)).comp continuous_fst).sub continuous_const)) |>.measurable.inv
  · exact Eventually.of_forall (fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (cluster_cross_repulsion_density_bound F G z R S hR hS hd p).1];exact (cluster_cross_repulsion_density_bound F G z R S hR hS hd p).2)

theorem cluster_raw_repulsion_decomposition (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    Integrable (clusterRawRepulsion F G z) (physicalSectorMeasure (ι⊕κ) (a+b))∧
    (∫p,clusterRawRepulsion F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b))=
      actualSectorRepulsion F*‖G.graph.1‖^2+‖F.graph.1‖^2*actualSectorRepulsion G+
      (∫p,clusterCrossRepulsionDensity F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b)):=by
  let L:=fun p:PhysicalJointSpace ι a=>repulsionWeight p.1*‖F.value p‖^2
  let R':=fun p:PhysicalJointSpace κ b=>repulsionWeight p.1*‖G.value p‖^2
  have hL:=cluster_position_product_integral L (fun p=>‖G.value p‖^2)
    (actual_sector_repulsion_integrable F) ((physical_sector_test_memLp G).1.integrable_norm_pow (by norm_num)) z
  have hR':=cluster_position_product_integral (fun p=>‖F.value p‖^2) R'
    ((physical_sector_test_memLp F).1.integrable_norm_pow (by norm_num)) (actual_sector_repulsion_integrable G) z
  have hC:=cluster_cross_repulsion_density_integrable F G z R S hR hS hd
  have H:clusterRawRepulsion F G z=fun p=>L (clusterLeftPoint p)*‖G.value (clusterRightPoint z p)‖^2+
      ‖F.value (clusterLeftPoint p)‖^2*R' (clusterRightPoint z p)+clusterCrossRepulsionDensity F G z p:=by
    funext p
    unfold clusterRawRepulsion clusterCrossRepulsionDensity
    rw [repulsion_weight_cluster_split p.1 z,cluster_labeled_mass_factor]
    unfold L R' clusterLeftPoint clusterRightPoint
    ring
  rw [H]
  refine ⟨(hL.1.add hR'.1).add hC,?_⟩
  change (∫p,((fun p=>L (clusterLeftPoint p)*‖G.value (clusterRightPoint z p)‖^2)+(fun p=>‖F.value (clusterLeftPoint p)‖^2*R' (clusterRightPoint z p))) p+clusterCrossRepulsionDensity F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b))=_
  rw [integral_add (hL.1.add hR'.1) hC]
  change (∫p,L (clusterLeftPoint p)*‖G.value (clusterRightPoint z p)‖^2+‖F.value (clusterLeftPoint p)‖^2*R' (clusterRightPoint z p) ∂physicalSectorMeasure (ι⊕κ) (a+b))+_ =_
  rw [integral_add hL.1 hR'.1,hL.2,hR'.2,actual_sector_mass_integral,actual_sector_mass_integral]
  rfl

theorem actual_cluster_sector_repulsion (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S):
    actualSectorRepulsion (actualNormalizedClusterSectorTest F G z)=
      actualSectorRepulsion F*‖G.graph.1‖^2+‖F.graph.1‖^2*actualSectorRepulsion G+
      (∫p,clusterCrossRepulsionDensity F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b)):=by
  have hR0:=cluster_raw_repulsion_decomposition F G z R S hR hS hd
  let c:=clusterNormalization ι κ a b
  have hN:∀p,‖(actualNormalizedClusterSectorTest F G z).value p‖^2=
      c^2*‖actualClusterWave F G z p‖^2:=by
    intro p
    change ‖(c:ℂ)•actualClusterWave F G z p‖^2=_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold actualSectorRepulsion
  simp_rw [hN,actual_cluster_wave_normSq_pointwise F G z R S hR hS hd]
  have H(p:PhysicalJointSpace (ι⊕κ) (a+b)):
      repulsionWeight p.1*(c^2*((clusterBlocks ι κ a b).card:ℝ)*∑g:ClusterPermGroup ι κ a b,actualClusterLabeledMass F G z (physicalJointPerm g.1 g.2 p))=
      c^2*((clusterBlocks ι κ a b).card:ℝ)*(∑g:ClusterPermGroup ι κ a b,clusterRawRepulsion F G z (physicalJointPerm g.1 g.2 p)):=by
    have hG(g:ClusterPermGroup ι κ a b):clusterRawRepulsion F G z (physicalJointPerm g.1 g.2 p)=
        repulsionWeight p.1*actualClusterLabeledMass F G z (physicalJointPerm g.1 g.2 p):=by
      unfold clusterRawRepulsion
      rw [show (physicalJointPerm g.1 g.2 p).1=p.1∘g.1 from rfl,repulsion_weight_perm]
    simp_rw [hG,←Finset.mul_sum]
    ring
  -- The multiplication association in the wave formula is literal.
  have H'(p:PhysicalJointSpace (ι⊕κ) (a+b)):
      repulsionWeight p.1*(c^2*(((clusterBlocks ι κ a b).card:ℝ)*∑g:ClusterPermGroup ι κ a b,actualClusterLabeledMass F G z (physicalJointPerm g.1 g.2 p)))=
      c^2*((clusterBlocks ι κ a b).card:ℝ)*(∑g:ClusterPermGroup ι κ a b,clusterRawRepulsion F G z (physicalJointPerm g.1 g.2 p)):=by
    rw [←H];ring
  simp_rw [H',integral_const_mul]
  have hI(g:ClusterPermGroup ι κ a b):Integrable (fun p=>clusterRawRepulsion F G z (physicalJointPerm g.1 g.2 p)) (physicalSectorMeasure (ι⊕κ) (a+b)):=by
    have H':Integrable ((clusterRawRepulsion F G z)∘physicalJointPermEquiv g.1 g.2) (physicalSectorMeasure (ι⊕κ) (a+b)):=
      ((physical_joint_perm_preserving g.1 g.2).integrable_comp_emb (physicalJointPermEquiv g.1 g.2).measurableEmbedding).2 hR0.1
    change Integrable (fun p=>clusterRawRepulsion F G z (physicalJointPermEquiv g.1 g.2 p)) (physicalSectorMeasure (ι⊕κ) (a+b)) at H'
    simpa only [physical_joint_perm_equiv_apply] using H'
  rw [integral_finset_sum _ (fun g _=>hI g)]
  have hEq(g:ClusterPermGroup ι κ a b):(∫p,clusterRawRepulsion F G z (physicalJointPerm g.1 g.2 p) ∂physicalSectorMeasure (ι⊕κ) (a+b))=
      ∫p,clusterRawRepulsion F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b):=by
    simp_rw [←physical_joint_perm_equiv_apply]
    rw [(physical_joint_perm_preserving g.1 g.2).integral_comp (physicalJointPermEquiv g.1 g.2).measurableEmbedding]
  simp_rw [hEq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hR0.2]
  have hc:0<((clusterBlocks ι κ a b).card:ℝ)*(Fintype.card (ClusterPermGroup ι κ a b):ℝ):=
    mul_pos (by exact_mod_cast (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b))) (by exact_mod_cast Fintype.card_pos (α:=ClusterPermGroup ι κ a b))
  unfold c clusterNormalization
  rw [inv_pow,Real.sq_sqrt hc.le]
  have hn:((clusterBlocks ι κ a b).card:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (cluster_blocks_pos (ι:=ι) (κ:=κ) (a:=a) (b:=b)))
  field_simp [hn]
  <;> unfold actualSectorRepulsion <;> ring
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_raw_repulsion_decomposition
#print axioms NeutralFrohlichFock.actual_cluster_sector_repulsion
