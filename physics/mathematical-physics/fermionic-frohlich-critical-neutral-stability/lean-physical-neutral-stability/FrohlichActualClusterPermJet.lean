import FrohlichActualClusterRawJet

noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

def clusterLabeledJet (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:ι⊕κ)(l:Fin 3):ℂ:=
  match i with
  | Sum.inl i=>F.jet (i,l) (clusterLeftPoint p) (s∘Sum.inl)*G.value (clusterRightPoint z p) (s∘Sum.inr)
  | Sum.inr i=>F.value (clusterLeftPoint p) (s∘Sum.inl)*G.jet (i,l) (clusterRightPoint z p) (s∘Sum.inr)

theorem cluster_labeled_jet_eq (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:ι⊕κ)(l:Fin 3):
    fderiv ℝ (fun p=>actualClusterLabeled F G z p s) p (electronicDirection i (physBasis l),0)=clusterLabeledJet F G z p s i l:=by
  cases i with
  | inl i=>exact actual_cluster_labeled_jet_left F G z p s i l
  | inr i=>exact actual_cluster_labeled_jet_right F G z p s i l

theorem cluster_perm_line (p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι⊕κ)(v:PhysSpace)
    (π:Equiv.Perm (ι⊕κ))(τ:Equiv.Perm (Fin (a+b)))(t:ℝ):
    physicalJointPerm π τ (p+t•(electronicDirection i v,0))=
      physicalJointPerm π τ p+t•(electronicDirection (π.symm i) v,0):=by
  apply Prod.ext
  · funext j
    by_cases hj:j=π.symm i
    · subst j;simp [physicalJointPerm,electronicDirection]
    · have H:π j≠i:=fun h=>hj (π.injective (by simpa using h))
      simp [physicalJointPerm,electronicDirection,Function.update_of_ne hj,Function.update_of_ne H]
  · funext j;simp [physicalJointPerm]

theorem cluster_term_smooth (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (s:(ι⊕κ)→Fin q)(g:ClusterPermGroup ι κ a b):
    ContDiff ℝ 1 (fun p=>clusterTerm F G z p s g):=
  contDiff_const.mul ((actual_cluster_labeled_smooth F G z (s∘g.1)).comp (cluster_joint_perm_smooth g.1 g.2))

def clusterTermJet (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(g:ClusterPermGroup ι κ a b)(i:ι⊕κ)(l:Fin 3):ℂ:=
  clusterSign g.1*clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm i) l

theorem cluster_term_jet_eq (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(g:ClusterPermGroup ι κ a b)(i:ι⊕κ)(l:Fin 3):
    fderiv ℝ (fun p=>clusterTerm F G z p s g) p (electronicDirection i (physBasis l),0)=clusterTermJet F G z p s g i l:=by
  let d:PhysicalJointSpace (ι⊕κ) (a+b):=(electronicDirection i (physBasis l),0)
  let e:PhysicalJointSpace (ι⊕κ) (a+b):=(electronicDirection (g.1.symm i) (physBasis l),0)
  have H:=cluster_deriv_line (fun p=>clusterTerm F G z p s g) (cluster_term_smooth F G z s g) p d
  have hEq:(fun t:ℝ=>clusterTerm F G z (p+t•d) s g)=
      fun t=>clusterSign g.1*actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p+t•e) (s∘g.1):=by
    funext t;unfold clusterTerm d e;rw [cluster_perm_line]
  have H':= (cluster_deriv_line (fun p=>actualClusterLabeled F G z p (s∘g.1))
    (actual_cluster_labeled_smooth F G z (s∘g.1)) (physicalJointPerm g.1 g.2 p) e).const_mul (clusterSign g.1)
  rw [hEq] at H
  have h:=H.deriv.symm.trans H'.deriv
  unfold d e at h
  rw [cluster_labeled_jet_eq] at h
  exact h

theorem cluster_term_jet_same_block (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(g h:ClusterPermGroup ι κ a b)
    (i:ι⊕κ)(l:Fin 3)(hh:h∈clusterBlocks ι κ a b):
    clusterTermJet F G z p s (g*h) i l=clusterTermJet F G z p s g i l:=by
  rw [←cluster_term_jet_eq,←cluster_term_jet_eq]
  rw [show (fun p=>clusterTerm F G z p s (g*h))=(fun p=>clusterTerm F G z p s g) from
    funext (fun p=>cluster_term_same_block F G z p s g h hh)]

theorem actual_cluster_wave_jet_sum (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:ι⊕κ)(l:Fin 3):
    (actualClusterSectorTest F G z).jet (i,l) p s=
      ∑g:ClusterPermGroup ι κ a b,clusterTermJet F G z p s g i l:=by
  let L:ComplexSpinTensor (ι⊕κ) q→L[ℝ]ℂ:=(EuclideanSpace.proj s).restrictScalars ℝ
  have h: fderiv ℝ (fun p=>L ((actualClusterSectorTest F G z).value p)) p
      (electronicDirection i (physBasis l),0)=L ((actualClusterSectorTest F G z).jet (i,l) p):=by
    unfold PhysicalSectorTest.jet
    change (fderiv ℝ (L∘(actualClusterSectorTest F G z).value) p) _=_
    rw [fderiv_comp p L.differentiableAt ((actualClusterSectorTest F G z).smooth.differentiable le_rfl p),L.fderiv,ContinuousLinearMap.comp_apply]
  change _=_
  rw [←show fderiv ℝ (fun p=>L ((actualClusterSectorTest F G z).value p)) p
      (electronicDirection i (physBasis l),0)=(actualClusterSectorTest F G z).jet (i,l) p s from h]
  have hW:(fun p=>L ((actualClusterSectorTest F G z).value p))=
      fun p=>∑g:ClusterPermGroup ι κ a b,clusterTerm F G z p s g:=by
    funext x
    change actualClusterWave F G z x s=_
    rw [actual_cluster_wave_apply,Fintype.sum_prod_type]
    rfl
  rw [hW,fderiv_fun_sum (fun g _=>(cluster_term_smooth F G z s g).differentiable le_rfl p),ContinuousLinearMap.sum_apply]
  simp_rw [cluster_term_jet_eq]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_term_jet_eq
#print axioms NeutralFrohlichFock.actual_cluster_wave_jet_sum
