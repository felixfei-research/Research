import FrohlichActualClusterFieldCoefficient
/-! Exact physical spin pairing on adjacent separated cluster sectors.
The spectator spin norm is obtained by explicit finite product sums. -/
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance : InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ ℂ
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

theorem cluster_real_spin_sum {I:Type*}[Fintype I][DecidableEq I](u v:ComplexSpinTensor I q):
    inner ℝ u v=∑s:I→Fin q,inner ℝ (u s) (v s):=by
  change (inner ℂ u v).re=_
  rw [PiLp.inner_apply]
  change (∑s:I→Fin q,inner ℂ (u s) (v s)).re=_
  exact map_sum Complex.reCLM _ _

theorem cluster_scalar_pair_right (u v w:ℂ):
    inner ℝ (u*w) (v*w)=inner ℝ u v*‖w‖^2:=by
  rw [Complex.sq_norm]
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring
theorem cluster_scalar_pair_left (u v w:ℂ):
    inner ℝ (w*u) (w*v)=‖w‖^2*inner ℝ u v:=by
  rw [mul_comm w u,mul_comm w v,cluster_scalar_pair_right,mul_comm]

theorem cluster_spin_pair_right (u v:ComplexSpinTensor ι q)(w:ComplexSpinTensor κ q):
    (∑s:(ι⊕κ)→Fin q,inner ℝ (u (s∘Sum.inl)*w (s∘Sum.inr)) (v (s∘Sum.inl)*w (s∘Sum.inr)))=
      inner ℝ u v*‖w‖^2:=by
  let e:=Equiv.sumArrowEquivProdArrow ι κ (Fin q)
  rw [←Equiv.sum_comp e.symm (fun s=>inner ℝ (u (s∘Sum.inl)*w (s∘Sum.inr)) (v (s∘Sum.inl)*w (s∘Sum.inr))),
    Fintype.sum_prod_type,cluster_real_spin_sum,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change inner ℝ (u s*w t) (v s*w t)=_
  exact cluster_scalar_pair_right _ _ _

theorem cluster_spin_pair_left (u:ComplexSpinTensor ι q)(v w:ComplexSpinTensor κ q):
    (∑s:(ι⊕κ)→Fin q,inner ℝ (u (s∘Sum.inl)*v (s∘Sum.inr)) (u (s∘Sum.inl)*w (s∘Sum.inr)))=
      ‖u‖^2*inner ℝ v w:=by
  let e:=Equiv.sumArrowEquivProdArrow ι κ (Fin q)
  rw [←Equiv.sum_comp e.symm (fun s=>inner ℝ (u (s∘Sum.inl)*v (s∘Sum.inr)) (u (s∘Sum.inl)*w (s∘Sum.inr))),
    Fintype.sum_prod_type,EuclideanSpace.norm_sq_eq,cluster_real_spin_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change inner ℝ (u s*v t) (u s*w t)=_
  exact cluster_scalar_pair_left _ _ _

theorem cluster_sign_pair {I:Type*}[Fintype I][DecidableEq I](π:Equiv.Perm I)(u v:ℂ):
    inner ℝ (clusterSign π*u) (clusterSign π*v)=inner ℝ u v:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with H|H <;> simp [clusterSign,H]

def clusterLeftPairDensity (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace):ℝ:=
  inner ℝ (F.value (clusterLeftPoint p)) (V.value ((clusterLeftPoint p).1,Fin.cons y (clusterLeftPoint p).2))*
    ‖G.value (clusterRightPoint z p)‖^2

def clusterRightPairDensity (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace):ℝ:=
  ‖F.value (clusterLeftPoint p)‖^2*
    inner ℝ (G.value (clusterRightPoint z p)) (V.value ((clusterRightPoint z p).1,Fin.cons (y-z) (clusterRightPoint z p).2))

theorem cluster_left_reference_spin_sum (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)
    (g:ClusterPermGroup ι κ a b):
    (∑s:(ι⊕κ)→Fin q,inner ℝ (clusterTerm F G z p s g)
      (clusterTerm V G z (clusterLeftInsertPoint p y) s (clusterLeftReference g)))=
       clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 p) y:=by
  let u:=physicalJointPerm g.1 g.2 p
  let f:=F.value (clusterLeftPoint u)
  let v:=V.value ((clusterLeftPoint u).1,Fin.cons y (clusterLeftPoint u).2)
  let w:=G.value (clusterRightPoint z u)
  have H(s:(ι⊕κ)→Fin q):inner ℝ (clusterTerm F G z p s g)
      (clusterTerm V G z (clusterLeftInsertPoint p y) s (clusterLeftReference g))=
      inner ℝ (f ((s∘g.1)∘Sum.inl)*w ((s∘g.1)∘Sum.inr))
        (v ((s∘g.1)∘Sum.inl)*w ((s∘g.1)∘Sum.inr)):=by
    unfold clusterTerm clusterLeftReference actualClusterLabeled
    dsimp only [Prod.fst,Prod.snd]
    rw [cluster_left_insert_aligned_left,cluster_left_insert_aligned_right,cluster_sign_pair]
  simp_rw [H]
  calc
    _=∑s:(ι⊕κ)→Fin q,inner ℝ (f (s∘Sum.inl)*w (s∘Sum.inr)) (v (s∘Sum.inl)*w (s∘Sum.inr)):=
      Equiv.sum_comp (Equiv.arrowCongr g.1.symm (Equiv.refl (Fin q))) (fun s=>inner ℝ (f (s∘Sum.inl)*w (s∘Sum.inr)) (v (s∘Sum.inl)*w (s∘Sum.inr)))
    _=_:=cluster_spin_pair_right f v w

theorem cluster_right_reference_spin_sum (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(g:ClusterPermGroup ι κ a b):
    (∑s:(ι⊕κ)→Fin q,inner ℝ (clusterTerm F G z p s g)
      (clusterTerm F V z (clusterRightInsertPoint p y) s (clusterRightReference g)))=
       clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 p) y:=by
  let u:=physicalJointPerm g.1 g.2 p
  let f:=F.value (clusterLeftPoint u)
  let w:=G.value (clusterRightPoint z u)
  let v:=V.value ((clusterRightPoint z u).1,Fin.cons (y-z) (clusterRightPoint z u).2)
  have H(s:(ι⊕κ)→Fin q):inner ℝ (clusterTerm F G z p s g)
      (clusterTerm F V z (clusterRightInsertPoint p y) s (clusterRightReference g))=
      inner ℝ (f ((s∘g.1)∘Sum.inl)*w ((s∘g.1)∘Sum.inr))
        (f ((s∘g.1)∘Sum.inl)*v ((s∘g.1)∘Sum.inr)):=by
    unfold clusterTerm clusterRightReference actualClusterLabeled
    dsimp only [Prod.fst,Prod.snd]
    rw [cluster_right_insert_aligned_left,cluster_right_insert_aligned_right,cluster_sign_pair]
  simp_rw [H]
  calc
    _=∑s:(ι⊕κ)→Fin q,inner ℝ (f (s∘Sum.inl)*w (s∘Sum.inr)) (f (s∘Sum.inl)*v (s∘Sum.inr)):=
      Equiv.sum_comp (Equiv.arrowCongr g.1.symm (Equiv.refl (Fin q))) (fun s=>inner ℝ (f (s∘Sum.inl)*w (s∘Sum.inr)) (f (s∘Sum.inl)*v (s∘Sum.inr)))
    _=_:=cluster_spin_pair_left f w v

theorem actual_cluster_left_pair_density (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y‖≤R):
    inner ℝ (actualClusterWave F G z p) (actualClusterWave V G z (clusterLeftInsertPoint p y))=
      ((clusterBlocks ι κ (a+1) b).card:ℝ)*
        ∑g:ClusterPermGroup ι κ a b,clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 p) y:=by
  rw [cluster_real_spin_sum]
  simp_rw [actual_cluster_left_double_orbit F V G z R S hF hV hG hd p y hy,←Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  exact cluster_left_reference_spin_sum F V G z p y g

theorem actual_cluster_right_pair_density (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y-z‖≤S):
    inner ℝ (actualClusterWave F G z p) (actualClusterWave F V z (clusterRightInsertPoint p y))=
      ((clusterBlocks ι κ a (b+1)).card:ℝ)*
        ∑g:ClusterPermGroup ι κ a b,clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 p) y:=by
  rw [cluster_real_spin_sum]
  simp_rw [actual_cluster_right_double_orbit F G V z R S hF hG hV hd p y hy,←Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  exact cluster_right_reference_spin_sum F G V z p y g

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_left_pair_density
#print axioms NeutralFrohlichFock.actual_cluster_right_pair_density
