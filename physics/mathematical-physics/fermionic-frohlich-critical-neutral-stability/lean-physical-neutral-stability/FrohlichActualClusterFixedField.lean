import FrohlichActualClusterElectronFieldAverage
/-! The actual physical adjacent-sector field expectation of the
normalized product reduces to the original cluster marginal with the
correct original annihilation coefficient. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _

theorem cluster_vertex_integral_scale {I:Type*}[Fintype I](φ:(I→PhysSpace)×PhysSpace→ℝ)(c:ℝ):
    clusterVertexIntegral (fun p=>c*φ p)=c*clusterVertexIntegral φ:=by
  unfold clusterVertexIntegral
  have H(X:I→PhysSpace)(i:I):(∫y,physicalCoulombField (X i) y*(c*φ (X,y)))=
      c*(∫y,physicalCoulombField (X i) y*φ (X,y)):=by
    simp_rw [←mul_assoc,mul_comm (physicalCoulombField _ _) c,mul_assoc,integral_const_mul]
  simp_rw [H,←Finset.mul_sum,integral_const_mul]

def actualClusterLeftAdjacentDensity (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):ℝ:=
  ∫t, inner ℝ ((actualNormalizedClusterSectorTest F G z).value (X,t))
    ((actualNormalizedClusterSectorTest V G z).value (clusterLeftInsertPoint (X,t) y)) ∂ν (a+b)

def actualClusterRightAdjacentDensity (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(X:(ι⊕κ)→PhysSpace)(y:PhysSpace):ℝ:=
  ∫t, inner ℝ ((actualNormalizedClusterSectorTest F G z).value (X,t))
    ((actualNormalizedClusterSectorTest F V z).value (clusterRightInsertPoint (X,t) y)) ∂ν (a+b)

theorem actual_cluster_left_adjacent_field (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S):
    Real.sqrt ((a:ℝ)+b+1)*clusterVertexIntegral (fun p=>actualClusterLeftAdjacentDensity F V G z p.1 p.2)=
      Real.sqrt ((a:ℝ)+1)*clusterVertexIntegral (fun p=>clusterLeftPhononFactor F V G z p.1 p.2):=by
  rw [←cluster_vertex_integral_scale]
  have h:=cluster_left_phonon_factor_regular F V G z
  have H:(fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>Real.sqrt ((a:ℝ)+b+1)*actualClusterLeftAdjacentDensity F V G z p.1 p.2)=
      fun p=>(Real.sqrt ((a:ℝ)+1)/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*∑π:Equiv.Perm (ι⊕κ),clusterLeftPhononFactor F V G z (p.1∘π) p.2:=by
    funext p
    exact actual_cluster_left_phonon_average_all F V G z R S hF hV hG hd p.1 p.2
  rw [H]
  exact cluster_vertex_average_integral _ h.1 h.2 _

theorem actual_cluster_right_adjacent_field (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S):
    Real.sqrt ((a:ℝ)+b+1)*clusterVertexIntegral (fun p=>actualClusterRightAdjacentDensity F G V z p.1 p.2)=
      Real.sqrt ((b:ℝ)+1)*clusterVertexIntegral (fun p=>clusterRightPhononFactor F G V z p.1 p.2):=by
  rw [←cluster_vertex_integral_scale]
  have h:=cluster_right_phonon_factor_regular F G V z
  have H:(fun p:((ι⊕κ)→PhysSpace)×PhysSpace=>Real.sqrt ((a:ℝ)+b+1)*actualClusterRightAdjacentDensity F G V z p.1 p.2)=
      fun p=>(Real.sqrt ((b:ℝ)+1)/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*∑π:Equiv.Perm (ι⊕κ),clusterRightPhononFactor F G V z (p.1∘π) p.2:=by
    funext p
    exact actual_cluster_right_phonon_average_all F G V z R S hF hG hV hd p.1 p.2
  rw [H]
  exact cluster_vertex_average_integral _ h.1 h.2 _

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_left_adjacent_field
#print axioms NeutralFrohlichFock.actual_cluster_right_adjacent_field
