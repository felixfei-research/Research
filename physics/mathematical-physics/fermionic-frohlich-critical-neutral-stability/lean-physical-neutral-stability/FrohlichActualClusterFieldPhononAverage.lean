import FrohlichActualClusterPhononPairIntegral
/-! Integrating all the actual old phonon coordinates eliminates their
permutation multiplicity in the separated adjacent-sector density. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

theorem cluster_phonon_perm_preserving {k:ℕ}(τ:Equiv.Perm (Fin k)):
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _:Fin k=>PhysSpace) τ.symm) (ν k) (ν k):=by
  simp only [ν,particleVolume_eq_volume]
  exact volume_measurePreserving_piCongrLeft _ _

theorem cluster_phonon_perm_apply {k:ℕ}(τ:Equiv.Perm (Fin k))(t:Sector k):
    MeasurableEquiv.piCongrLeft (fun _:Fin k=>PhysSpace) τ.symm t=t∘τ:=by
  funext j
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin k=>PhysSpace) τ.symm t (τ j)

theorem cluster_left_perm_phonon_integral (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace)(g:ClusterPermGroup ι κ a b):
    Integrable (fun t=>clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 (X,t)) y) (ν (a+b))∧
    (∫t,clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 (X,t)) y ∂ν (a+b))=
       clusterLeftPhononFactor F V G z (X∘g.1) y:=by
  let e:=MeasurableEquiv.piCongrLeft (fun _:Fin (a+b)=>PhysSpace) g.2.symm
  have H:(fun t=>clusterLeftPairDensity F V G z (physicalJointPerm g.1 g.2 (X,t)) y)=
      (fun t=>clusterLeftPairDensity F V G z (X∘g.1,t) y)∘e:=by
    funext t
    change clusterLeftPairDensity F V G z (X∘g.1,t∘g.2) y=clusterLeftPairDensity F V G z (X∘g.1,e t) y
    rw [show e t=t∘g.2 from cluster_phonon_perm_apply g.2 t]
  have hE:MeasurePreserving e (ν (a+b)) (ν (a+b)):=cluster_phonon_perm_preserving g.2
  rw [H]
  have hF:=cluster_left_phonon_pair_integral F V G z (X∘g.1) y
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).2 hF.1,?_⟩
  change (∫t,clusterLeftPairDensity F V G z (X∘g.1,e t) y ∂ν (a+b))=_
  rw [hE.integral_comp e.measurableEmbedding (fun t=>clusterLeftPairDensity F V G z (X∘g.1,t) y),hF.2]

theorem cluster_right_perm_phonon_integral (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)
    (X:(ι⊕κ)→PhysSpace)(y:PhysSpace)(g:ClusterPermGroup ι κ a b):
    Integrable (fun t=>clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 (X,t)) y) (ν (a+b))∧
    (∫t,clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 (X,t)) y ∂ν (a+b))=
       clusterRightPhononFactor F G V z (X∘g.1) y:=by
  let e:=MeasurableEquiv.piCongrLeft (fun _:Fin (a+b)=>PhysSpace) g.2.symm
  have H:(fun t=>clusterRightPairDensity F G V z (physicalJointPerm g.1 g.2 (X,t)) y)=
      (fun t=>clusterRightPairDensity F G V z (X∘g.1,t) y)∘e:=by
    funext t
    change clusterRightPairDensity F G V z (X∘g.1,t∘g.2) y=clusterRightPairDensity F G V z (X∘g.1,e t) y
    rw [show e t=t∘g.2 from cluster_phonon_perm_apply g.2 t]
  have hE:MeasurePreserving e (ν (a+b)) (ν (a+b)):=cluster_phonon_perm_preserving g.2
  rw [H]
  have hF:=cluster_right_phonon_pair_integral F G V z (X∘g.1) y
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).2 hF.1,?_⟩
  change (∫t,clusterRightPairDensity F G V z (X∘g.1,e t) y ∂ν (a+b))=_
  rw [hE.integral_comp e.measurableEmbedding (fun t=>clusterRightPairDensity F G V z (X∘g.1,t) y),hF.2]

theorem cluster_adjacent_average_cancel (f:Equiv.Perm (ι⊕κ)→ℝ)(c:ℝ):
    (c/(Fintype.card (ClusterPermGroup ι κ a b):ℝ))*(∑g:ClusterPermGroup ι κ a b,f g.1)=
      (c/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*∑π:Equiv.Perm (ι⊕κ),f π:=by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  rw [show Fintype.card (ClusterPermGroup ι κ a b)=Fintype.card (Equiv.Perm (ι⊕κ))*Fintype.card (Equiv.Perm (Fin (a+b))) from Fintype.card_prod _ _]
  push_cast
  have hG:(Fintype.card (Equiv.Perm (Fin (a+b))):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm (Fin (a+b)))).ne'
  have hE:(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=Equiv.Perm (ι⊕κ))).ne'
  field_simp [hG,hE]

theorem actual_cluster_left_phonon_average (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (X:(ι⊕κ)→PhysSpace)(y:PhysSpace)(hy:‖y‖≤R):
    Real.sqrt ((a:ℝ)+b+1)*
      (∫t,inner ℝ ((actualNormalizedClusterSectorTest F G z).value (X,t))
          ((actualNormalizedClusterSectorTest V G z).value (clusterLeftInsertPoint (X,t) y)) ∂ν (a+b))=
      (Real.sqrt ((a:ℝ)+1)/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*
        ∑π:Equiv.Perm (ι⊕κ),clusterLeftPhononFactor F V G z (X∘π) y:=by
  rw [←integral_const_mul]
  simp_rw [actual_cluster_left_normalized_pair F V G z R S hF hV hG hd (X,_) y hy]
  rw [integral_const_mul,integral_finset_sum _ (fun g _=>(cluster_left_perm_phonon_integral F V G z X y g).1)]
  simp_rw [(cluster_left_perm_phonon_integral F V G z X y _).2]
  exact cluster_adjacent_average_cancel (a:=a) (b:=b) (fun π=>clusterLeftPhononFactor F V G z (X∘π) y) _

theorem actual_cluster_right_phonon_average (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (X:(ι⊕κ)→PhysSpace)(y:PhysSpace)(hy:‖y-z‖≤S):
    Real.sqrt ((a:ℝ)+b+1)*
      (∫t,inner ℝ ((actualNormalizedClusterSectorTest F G z).value (X,t))
          ((actualNormalizedClusterSectorTest F V z).value (clusterRightInsertPoint (X,t) y)) ∂ν (a+b))=
      (Real.sqrt ((b:ℝ)+1)/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*
        ∑π:Equiv.Perm (ι⊕κ),clusterRightPhononFactor F G V z (X∘π) y:=by
  rw [←integral_const_mul]
  simp_rw [actual_cluster_right_normalized_pair F G V z R S hF hG hV hd (X,_) y hy]
  rw [integral_const_mul,integral_finset_sum _ (fun g _=>(cluster_right_perm_phonon_integral F G V z X y g).1)]
  simp_rw [(cluster_right_perm_phonon_integral F G V z X y _).2]
  exact cluster_adjacent_average_cancel (a:=a) (b:=b) (fun π=>clusterRightPhononFactor F G V z (X∘π) y) _

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_left_phonon_average
#print axioms NeutralFrohlichFock.actual_cluster_right_phonon_average
