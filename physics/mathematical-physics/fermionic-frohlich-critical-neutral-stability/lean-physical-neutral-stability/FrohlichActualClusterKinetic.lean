import FrohlichActualClusterJetOrbit
/-! Exact kinetic factorization of one pair of physical boson sectors,
including all electronic coordinates and spin readouts. -/
noncomputable section
set_option maxHeartbeats 1800000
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

def clusterJetMassDensity (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι⊕κ)(l:Fin 3):ℝ:=
  ∑s:(ι⊕κ)→Fin q,‖clusterLabeledJet F G z p s i l‖^2

theorem cluster_spin_product_norm (v:ComplexSpinTensor ι q)(w:ComplexSpinTensor κ q):
    (∑s:(ι⊕κ)→Fin q,‖v (s∘Sum.inl)*w (s∘Sum.inr)‖^2)=‖v‖^2*‖w‖^2:=by
  let e:=Equiv.sumArrowEquivProdArrow ι κ (Fin q)
  rw [←Equiv.sum_comp e.symm (fun s=>‖v (s∘Sum.inl)*w (s∘Sum.inr)‖^2),Fintype.sum_prod_type,
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change ‖v s*w t‖^2=_
  rw [norm_mul,mul_pow]

theorem cluster_jet_mass_left (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι)(l:Fin 3):
    clusterJetMassDensity F G z p (Sum.inl i) l=‖F.jet (i,l) (clusterLeftPoint p)‖^2*‖G.value (clusterRightPoint z p)‖^2:=
  cluster_spin_product_norm _ _

theorem cluster_jet_mass_right (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(i:κ)(l:Fin 3):
    clusterJetMassDensity F G z p (Sum.inr i) l=‖F.value (clusterLeftPoint p)‖^2*‖G.jet (i,l) (clusterRightPoint z p)‖^2:=
  cluster_spin_product_norm _ _

theorem cluster_position_product_integral (u:PhysicalJointSpace ι a→ℝ)(v:PhysicalJointSpace κ b→ℝ)
    (hu:Integrable u (physicalSectorMeasure ι a))(hv:Integrable v (physicalSectorMeasure κ b))(z:PhysSpace):
    Integrable (fun p=>u (clusterLeftPoint p)*v (clusterRightPoint z p)) (physicalSectorMeasure (ι⊕κ) (a+b))∧
    (∫p,u (clusterLeftPoint p)*v (clusterRightPoint z p) ∂physicalSectorMeasure (ι⊕κ) (a+b))=
      (∫x,u x ∂physicalSectorMeasure ι a)*(∫y,v y ∂physicalSectorMeasure κ b):=by
  let e:=clusterJointChart (ι:=ι) (κ:=κ) (a:=a) (b:=b) z
  have hE:MeasurePreserving e (physicalSectorMeasure (ι⊕κ) (a+b)) ((physicalSectorMeasure ι a).prod (physicalSectorMeasure κ b)):=cluster_joint_chart_preserving z
  have H:(fun p=>u (clusterLeftPoint p)*v (clusterRightPoint z p))=fun p=>u (e p).1*v (e p).2:=by
    funext p;rw [show e p=(clusterLeftPoint p,clusterRightPoint z p) from cluster_joint_chart_apply z p]
  rw [H]
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).2 (hu.mul_prod hv),?_⟩
  rw [hE.integral_comp e.measurableEmbedding (fun w=>u w.1*v w.2),integral_prod_mul]

theorem cluster_jet_mass_integral (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (i:ι⊕κ)(l:Fin 3):
    Integrable (fun p=>clusterJetMassDensity F G z p i l) (physicalSectorMeasure (ι⊕κ) (a+b))∧
    (∫p,clusterJetMassDensity F G z p i l ∂physicalSectorMeasure (ι⊕κ) (a+b))=
      match i with
      | Sum.inl i=>‖F.graph.2 (i,l)‖^2*‖G.graph.1‖^2
      | Sum.inr i=>‖F.graph.1‖^2*‖G.graph.2 (i,l)‖^2:=by
  cases i with
  | inl i=>
    simp_rw [cluster_jet_mass_left]
    have H:=cluster_position_product_integral (fun p=>‖F.jet (i,l) p‖^2) (fun p=>‖G.value p‖^2)
      ((physical_sector_test_memLp F).2 (i,l) |>.integrable_norm_pow (by norm_num))
      ((physical_sector_test_memLp G).1.integrable_norm_pow (by norm_num)) z
    refine ⟨H.1,?_⟩
    rw [H.2]
    unfold PhysicalSectorTest.graph
    rw [lp_sq_norm_actual_integral,lp_sq_norm_actual_integral]
  | inr i=>
    simp_rw [cluster_jet_mass_right]
    have H:=cluster_position_product_integral (fun p=>‖F.value p‖^2) (fun p=>‖G.jet (i,l) p‖^2)
      ((physical_sector_test_memLp F).1.integrable_norm_pow (by norm_num))
      ((physical_sector_test_memLp G).2 (i,l) |>.integrable_norm_pow (by norm_num)) z
    refine ⟨H.1,?_⟩
    rw [H.2]
    unfold PhysicalSectorTest.graph
    rw [lp_sq_norm_actual_integral,lp_sq_norm_actual_integral]

def clusterKineticDensity (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b)):ℝ:=
  ∑j:(ι⊕κ)×Fin 3,clusterJetMassDensity F G z p j.1 j.2

theorem cluster_kinetic_density_integral (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace):
    Integrable (clusterKineticDensity F G z) (physicalSectorMeasure (ι⊕κ) (a+b))∧
    (∫p,clusterKineticDensity F G z p ∂physicalSectorMeasure (ι⊕κ) (a+b))=
      (∑j:ι×Fin 3,‖F.graph.2 j‖^2)*‖G.graph.1‖^2+‖F.graph.1‖^2*(∑j:κ×Fin 3,‖G.graph.2 j‖^2):=by
  unfold clusterKineticDensity
  refine ⟨integrable_finset_sum _ (fun j _=>(cluster_jet_mass_integral F G z j.1 j.2).1),?_⟩
  rw [integral_finset_sum _ (fun j _=>(cluster_jet_mass_integral F G z j.1 j.2).1)]
  simp_rw [(cluster_jet_mass_integral F G z _ _).2]
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]

theorem cluster_kinetic_density_reindex (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(π:Equiv.Perm (ι⊕κ)):
    (∑j:(ι⊕κ)×Fin 3,∑s:(ι⊕κ)→Fin q,‖clusterLabeledJet F G z p (s∘π) (π.symm j.1) j.2‖^2)=
      clusterKineticDensity F G z p:=by
  have H(j:(ι⊕κ)×Fin 3):(∑s:(ι⊕κ)→Fin q,‖clusterLabeledJet F G z p (s∘π) (π.symm j.1) j.2‖^2)=
      clusterJetMassDensity F G z p (π.symm j.1) j.2:=
    Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin q))) (fun s=>‖clusterLabeledJet F G z p s (π.symm j.1) j.2‖^2)
  simp_rw [H]
  exact Equiv.sum_comp (Equiv.prodCongr π.symm (Equiv.refl (Fin 3))) (fun j=>clusterJetMassDensity F G z p j.1 j.2)

theorem cluster_unscaled_kinetic_density (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b)):
    (∑j:(ι⊕κ)×Fin 3,‖(actualClusterSectorTest F G z).jet j p‖^2)=
      ((clusterBlocks ι κ a b).card:ℝ)*∑g:ClusterPermGroup ι κ a b,clusterKineticDensity F G z (physicalJointPerm g.1 g.2 p):=by
  simp_rw [EuclideanSpace.norm_sq_eq]
  have H(j:(ι⊕κ)×Fin 3)(s:(ι⊕κ)→Fin q):‖(actualClusterSectorTest F G z).jet j p s‖^2=
      ((clusterBlocks ι κ a b).card:ℝ)*∑g:ClusterPermGroup ι κ a b,‖clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm j.1) j.2‖^2:=by
    rcases j with ⟨i,l⟩
    exact actual_cluster_wave_jet_pointwise_mass F G z R S hR hS hd p s i l
  simp_rw [H,←Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  -- exchange the electronic and spin sums with the permutation sum
  have hSwap:(∑s:(ι⊕κ)→Fin q,∑j:(ι⊕κ)×Fin 3,∑g:ClusterPermGroup ι κ a b,‖clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm j.1) j.2‖^2)=
      ∑g:ClusterPermGroup ι κ a b,∑j:(ι⊕κ)×Fin 3,∑s:(ι⊕κ)→Fin q,‖clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm j.1) j.2‖^2:=by
    conv_lhs => 
      congr
      · skip
      · ext s
        rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    exact Finset.sum_comm
  rw [hSwap]
  apply Finset.sum_congr rfl
  intro g _
  exact cluster_kinetic_density_reindex F G z _ g.1

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_kinetic_density_integral
#print axioms NeutralFrohlichFock.cluster_unscaled_kinetic_density
