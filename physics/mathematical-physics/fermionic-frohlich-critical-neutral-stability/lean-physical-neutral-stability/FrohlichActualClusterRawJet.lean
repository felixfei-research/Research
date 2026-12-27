import FrohlichActualClusterConvolution
/-! Exact electronic derivative of the physical labeled product.
The derivative in a left-cluster coordinate differentiates only that
cluster, and similarly on the translated right. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

theorem cluster_deriv_line {X E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    [NormedAddCommGroup E][NormedSpace ℝ E](f:X→E)(hf:ContDiff ℝ 1 f)(p d:X):
    HasDerivAt (fun t:ℝ=>f (p+t•d)) (fderiv ℝ f p d) 0:=by
  have hline:HasDerivAt (fun t:ℝ=>p+t•d) d 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p
  have H:HasFDerivAt f (fderiv ℝ f p) (p+(0:ℝ)•d):=by simpa using (hf.differentiable le_rfl p).hasFDerivAt
  exact H.comp_hasDerivAt 0 hline

theorem cluster_left_line_left (p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι)(v:PhysSpace)(t:ℝ):
    clusterLeftPoint (p+t•(electronicDirection (Sum.inl i) v,0))=
      clusterLeftPoint p+t•(electronicDirection i v,0):=by
  apply Prod.ext
  · funext j
    by_cases hj:j=i
    · subst j;simp [clusterLeftPoint,electronicDirection]
    · simp [clusterLeftPoint,electronicDirection,Function.update_of_ne hj]
  · funext j
    simp [clusterLeftPoint]

theorem cluster_right_line_left (z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b))(i:ι)(v:PhysSpace)(t:ℝ):
    clusterRightPoint z (p+t•(electronicDirection (Sum.inl i) v,0))=clusterRightPoint z p:=by
  apply Prod.ext
  · funext j;simp [clusterRightPoint,electronicDirection]
  · funext j;simp [clusterRightPoint]

theorem cluster_left_line_right (p:PhysicalJointSpace (ι⊕κ) (a+b))(i:κ)(v:PhysSpace)(t:ℝ):
    clusterLeftPoint (p+t•(electronicDirection (Sum.inr i) v,0))=clusterLeftPoint p:=by
  apply Prod.ext
  · funext j;simp [clusterLeftPoint,electronicDirection]
  · funext j;simp [clusterLeftPoint]

theorem cluster_right_line_right (z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b))(i:κ)(v:PhysSpace)(t:ℝ):
    clusterRightPoint z (p+t•(electronicDirection (Sum.inr i) v,0))=
      clusterRightPoint z p+t•(electronicDirection i v,0):=by
  apply Prod.ext
  · funext j
    by_cases hj:j=i
    · subst j;simp [clusterRightPoint,electronicDirection];abel
    · simp [clusterRightPoint,electronicDirection,Function.update_of_ne hj]
  · funext j;simp [clusterRightPoint]

theorem cluster_spin_line_derivative {I:Type*}[Fintype I][DecidableEq I]{q n:ℕ}
    (F:PhysicalSectorTest I q n)(p:PhysicalJointSpace I n)(i:I)(l:Fin 3)(s:I→Fin q):
    HasDerivAt (fun t:ℝ=>F.value (p+t•(electronicDirection i (physBasis l),0)) s) (F.jet (i,l) p s) 0:=by
  let L:ComplexSpinTensor I q→L[ℝ]ℂ:=(EuclideanSpace.proj s).restrictScalars ℝ
  have H:=cluster_deriv_line F.value F.smooth p (electronicDirection i (physBasis l),0)
  exact L.hasFDerivAt.comp_hasDerivAt 0 H

theorem actual_cluster_labeled_jet_left (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:ι)(l:Fin 3):
    fderiv ℝ (fun p=>actualClusterLabeled F G z p s) p (electronicDirection (Sum.inl i) (physBasis l),0)=
      F.jet (i,l) (clusterLeftPoint p) (s∘Sum.inl)*G.value (clusterRightPoint z p) (s∘Sum.inr):=by
  let d:PhysicalJointSpace (ι⊕κ) (a+b):=(electronicDirection (Sum.inl i) (physBasis l),0)
  have H:=cluster_deriv_line (fun p=>actualClusterLabeled F G z p s) (actual_cluster_labeled_smooth F G z s) p d
  have hEq:(fun t:ℝ=>actualClusterLabeled F G z (p+t•d) s)=
      (fun t=>F.value (clusterLeftPoint p+t•(electronicDirection i (physBasis l),0)) (s∘Sum.inl)*
        G.value (clusterRightPoint z p) (s∘Sum.inr)):=by
    funext t
    unfold actualClusterLabeled d
    rw [cluster_left_line_left,cluster_right_line_left]
  have H' := (cluster_spin_line_derivative F (clusterLeftPoint p) i l (s∘Sum.inl)).mul_const
    (G.value (clusterRightPoint z p) (s∘Sum.inr))
  rw [hEq] at H
  exact H.deriv.symm.trans H'.deriv

theorem actual_cluster_labeled_jet_right (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:κ)(l:Fin 3):
    fderiv ℝ (fun p=>actualClusterLabeled F G z p s) p (electronicDirection (Sum.inr i) (physBasis l),0)=
      F.value (clusterLeftPoint p) (s∘Sum.inl)*G.jet (i,l) (clusterRightPoint z p) (s∘Sum.inr):=by
  let d:PhysicalJointSpace (ι⊕κ) (a+b):=(electronicDirection (Sum.inr i) (physBasis l),0)
  have H:=cluster_deriv_line (fun p=>actualClusterLabeled F G z p s) (actual_cluster_labeled_smooth F G z s) p d
  have hEq:(fun t:ℝ=>actualClusterLabeled F G z (p+t•d) s)=
      (fun t=>F.value (clusterLeftPoint p) (s∘Sum.inl)*
        G.value (clusterRightPoint z p+t•(electronicDirection i (physBasis l),0)) (s∘Sum.inr)):=by
    funext t
    unfold actualClusterLabeled d
    rw [cluster_left_line_right,cluster_right_line_right]
  have H' := (cluster_spin_line_derivative G (clusterRightPoint z p) i l (s∘Sum.inr)).const_mul
    (F.value (clusterLeftPoint p) (s∘Sum.inl))
  rw [hEq] at H
  exact H.deriv.symm.trans H'.deriv

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_labeled_jet_left
#print axioms NeutralFrohlichFock.actual_cluster_labeled_jet_right
