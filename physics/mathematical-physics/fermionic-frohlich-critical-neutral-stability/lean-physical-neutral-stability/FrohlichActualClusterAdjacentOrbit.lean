import FrohlichActualClusterAlignSupport
import FrohlichActualClusterFiniteRepulsion
/-! Full adjacent-sector double symmetry orbit reduction. Unlike a
postulated tensor-product identity, this derives the compatibility
multiplicity directly from disjoint physical supports. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
local instance : InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ ℂ

theorem cluster_adjacent_double_orbit {G H:Type*}[Fintype G][Group H][Fintype H][DecidableEq H]
    (B:Finset H)(w:G→ℂ)(v:H→ℂ)(φ:G→H)
    (hSame:∀g h,h∈B→v (φ g*h)=v (φ g))
    (hZero:∀g h,h∉B→w g=0∨v (φ g*h)=0):
    inner ℝ (∑g,w g) (∑h,v h)=(B.card:ℝ)*∑g,inner ℝ (w g) (v (φ g)):=by
  simp only [sum_inner,inner_sum]
  rw [Finset.sum_comm]
  have hrow(g:G):∑j:H,inner ℝ (w g) (v j)=(B.card:ℝ)*inner ℝ (w g) (v (φ g)):=by
    rw [←Equiv.sum_comp (Equiv.mulLeft (φ g)) (fun j=>inner ℝ (w g) (v j))]
    change ∑h:H,inner ℝ (w g) (v (φ g*h))=_
    have H1:(fun h:H=>inner ℝ (w g) (v (φ g*h)))=fun h=>if h∈B then inner ℝ (w g) (v (φ g)) else 0:=by
      funext h
      by_cases hh:h∈B
      · rw [if_pos hh,hSame g h hh]
      · rw [if_neg hh]
        rcases hZero g h hh with H|H <;> simp [H]
    rw [H1,←Finset.sum_filter]
    rw [show Finset.univ.filter (fun h:H=>h∈B)=B by ext h;simp]
    simp [nsmul_eq_mul];ring
  simp_rw [hrow]
  rw [Finset.mul_sum]

variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}

def clusterLeftReference (g:ClusterPermGroup ι κ a b):ClusterPermGroup ι κ (a+1) b:=
  (g.1,clusterLeftInsertPerm g.2)
def clusterRightReference (g:ClusterPermGroup ι κ a b):ClusterPermGroup ι κ a (b+1):=
  (g.1,clusterRightInsertPerm g.2)

theorem cluster_left_adjacent_incompatible_zero (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y‖≤R)(s:(ι⊕κ)→Fin q)
    (g:ClusterPermGroup ι κ a b)(h:ClusterPermGroup ι κ (a+1) b)(hh:h∉clusterBlocks ι κ (a+1) b):
    clusterTerm F G z p s g=0∨clusterTerm V G z (clusterLeftInsertPoint p y) s (clusterLeftReference g*h)=0:=by
  by_contra! hz
  have H1:actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p) (s∘g.1)≠0:=by
    intro h0;apply hz.1;unfold clusterTerm;rw [h0,mul_zero]
  let u:=physicalJointPerm g.1 (clusterLeftInsertPerm g.2) (clusterLeftInsertPoint p y)
  have H2:actualClusterLabeled V G z (physicalJointPerm h.1 h.2 u) ((s∘g.1)∘h.1)≠0:=by
    intro h0;apply hz.2
    change clusterSign (g.1*h.1)*actualClusterLabeled V G z (physicalJointPerm h.1 h.2 u) ((s∘g.1)∘h.1)=0
    rw [h0,mul_zero]
  have hU:=cluster_left_insert_alignment z R S p y g hy (cluster_labeled_support F G z R S hF hG _ _ H1)
  have hV':=cluster_labeled_support V G z R S hV hG _ _ H2
  exact hh (cluster_alignment_blocks z R S hd u h hU hV')

theorem cluster_right_adjacent_incompatible_zero (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y-z‖≤S)(s:(ι⊕κ)→Fin q)
    (g:ClusterPermGroup ι κ a b)(h:ClusterPermGroup ι κ a (b+1))(hh:h∉clusterBlocks ι κ a (b+1)):
    clusterTerm F G z p s g=0∨clusterTerm F V z (clusterRightInsertPoint p y) s (clusterRightReference g*h)=0:=by
  by_contra! hz
  have H1:actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p) (s∘g.1)≠0:=by
    intro h0;apply hz.1;unfold clusterTerm;rw [h0,mul_zero]
  let u:=physicalJointPerm g.1 (clusterRightInsertPerm g.2) (clusterRightInsertPoint p y)
  have H2:actualClusterLabeled F V z (physicalJointPerm h.1 h.2 u) ((s∘g.1)∘h.1)≠0:=by
    intro h0;apply hz.2
    change clusterSign (g.1*h.1)*actualClusterLabeled F V z (physicalJointPerm h.1 h.2 u) ((s∘g.1)∘h.1)=0
    rw [h0,mul_zero]
  have hU:=cluster_right_insert_alignment z R S p y g hy (cluster_labeled_support F G z R S hF hG _ _ H1)
  have hV':=cluster_labeled_support F V z R S hF hV _ _ H2
  exact hh (cluster_alignment_blocks z R S hd u h hU hV')

theorem cluster_wave_term_sum (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q):
    actualClusterWave F G z p s=∑g:ClusterPermGroup ι κ a b,clusterTerm F G z p s g:=by
  rw [actual_cluster_wave_apply,Fintype.sum_prod_type]
  rfl

theorem actual_cluster_left_double_orbit (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y‖≤R)(s:(ι⊕κ)→Fin q):
    inner ℝ (actualClusterWave F G z p s) (actualClusterWave V G z (clusterLeftInsertPoint p y) s)=
      ((clusterBlocks ι κ (a+1) b).card:ℝ)*∑g:ClusterPermGroup ι κ a b,
        inner ℝ (clusterTerm F G z p s g) (clusterTerm V G z (clusterLeftInsertPoint p y) s (clusterLeftReference g)):=by
  rw [cluster_wave_term_sum,cluster_wave_term_sum]
  exact cluster_adjacent_double_orbit _ _ _ clusterLeftReference
    (fun g h hh=>cluster_term_same_block V G z _ s (clusterLeftReference g) h hh)
    (fun g h hh=>cluster_left_adjacent_incompatible_zero F V G z R S hF hV hG hd p y hy s g h hh)

theorem actual_cluster_right_double_orbit (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:‖y-z‖≤S)(s:(ι⊕κ)→Fin q):
    inner ℝ (actualClusterWave F G z p s) (actualClusterWave F V z (clusterRightInsertPoint p y) s)=
      ((clusterBlocks ι κ a (b+1)).card:ℝ)*∑g:ClusterPermGroup ι κ a b,
        inner ℝ (clusterTerm F G z p s g) (clusterTerm F V z (clusterRightInsertPoint p y) s (clusterRightReference g)):=by
  rw [cluster_wave_term_sum,cluster_wave_term_sum]
  exact cluster_adjacent_double_orbit _ _ _ clusterRightReference
    (fun g h hh=>cluster_term_same_block F V z _ s (clusterRightReference g) h hh)
    (fun g h hh=>cluster_right_adjacent_incompatible_zero F G V z R S hF hG hV hd p y hy s g h hh)
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_left_double_orbit
#print axioms NeutralFrohlichFock.actual_cluster_right_double_orbit
