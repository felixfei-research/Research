import FrohlichActualClusterFieldPhononAverage
/-! The inserted phonon lies in exactly the corresponding localization
support if an adjacent-sector overlap is nonzero. This removes any
implicit exterior-vacuum contribution. -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]{q a b k:ℕ}
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor (ι⊕κ) q):=InnerProductSpace.rclikeToReal ℂ _
local instance (I:Type*)[Fintype I][DecidableEq I](q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _

def clusterRightOccupancy {k:ℕ}(z:PhysSpace)(S:ℝ)(t:Sector k):ℕ:=clusterOccupancy S (fun j=>t j-z)

theorem cluster_right_occupancy_labeled (z:PhysSpace)(R S:ℝ)(hd:0<‖z‖-R-S)(t:Sector (a+b))
    (hL:∀i:Fin a,‖t (Fin.castAdd b i)‖≤R)(hR:∀j:Fin b,‖t (Fin.natAdd a j)-z‖≤S):
    clusterRightOccupancy z S t=b:=by
  unfold clusterRightOccupancy clusterOccupancy
  rw [Fin.sum_univ_add]
  have hl(i:Fin a):¬‖t (Fin.castAdd b i)-z‖≤S:=by
    intro hi
    exact (Set.disjoint_left.mp (cluster_balls_disjoint z R S hd) (hL i) hi)
  simp [hl,hR]

theorem cluster_normalized_right_occupancy (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))
    (hn:(actualNormalizedClusterSectorTest F G z).value p≠0):
    clusterRightOccupancy z S p.2=b:=by
  have H:actualClusterWave F G z p≠0:=by
    intro H;apply hn;change (clusterNormalization ι κ a b:ℂ)•actualClusterWave F G z p=0;rw [H,smul_zero]
  have Hs:∃s,actualClusterWave F G z p s≠0:=by
    by_contra! h;apply H;ext s;exact h s
  obtain ⟨s,hs⟩:=Hs
  have Hg:∃g:ClusterPermGroup ι κ a b,clusterTerm F G z p s g≠0:=by
    by_contra! H;apply hs;rw [cluster_wave_term_sum];simp [H]
  obtain ⟨g,hg⟩:=Hg
  have hz:actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p) (s∘g.1)≠0:=by
    intro h;apply hg;simp [clusterTerm,h]
  obtain ⟨_,_,L,R'⟩:=cluster_labeled_support F G z R S hR hS _ _ hz
  have H':=cluster_right_occupancy_labeled z R S hd (physicalJointPerm g.1 g.2 p).2 L R'
  change clusterOccupancy S ((fun j=>p.2 j-z)∘g.2)=b at H'
  rwa [cluster_occupancy_perm] at H'

theorem cluster_insert_occupancy {n k:ℕ}(e:Fin n≃Fin (k+1))(t:Sector k)(y:PhysSpace)(R:ℝ):
    clusterOccupancy R ((Fin.cons y t)∘e)=clusterOccupancy R t+(if ‖y‖≤R then 1 else 0):=by
  unfold clusterOccupancy
  rw [show (∑j:Fin n,if ‖((Fin.cons (α:=fun _=>PhysSpace) y t)∘e) j‖≤R then 1 else 0)=
    ∑j:Fin (k+1),if ‖Fin.cons (α:=fun _=>PhysSpace) y t j‖≤R then 1 else 0 from Equiv.sum_comp e (fun j=>if ‖Fin.cons (α:=fun _=>PhysSpace) y t j‖≤R then (1:ℕ) else 0)]
  rw [Fin.sum_univ_succ]
  simp [add_comm]

theorem cluster_insert_right_occupancy {n k:ℕ}(e:Fin n≃Fin (k+1))(t:Sector k)(y z:PhysSpace)(S:ℝ):
    clusterRightOccupancy z S ((Fin.cons y t)∘e)=clusterRightOccupancy z S t+(if ‖y-z‖≤S then 1 else 0):=by
  unfold clusterRightOccupancy
  have H:(fun j=>((Fin.cons (α:=fun _=>PhysSpace) y t)∘e) j-z)=
      (Fin.cons (α:=fun _=>PhysSpace) (y-z) (fun j=>t j-z))∘e:=by
    funext j
    change Fin.cons (α:=fun _=>PhysSpace) y t (e j)-z=Fin.cons (α:=fun _=>PhysSpace) (y-z) (fun j=>t j-z) (e j)
    generalize e j=j'
    refine Fin.cases ?_ (fun i=>?_) j' <;> simp
  rw [H,cluster_insert_occupancy]

theorem actual_cluster_left_pair_outside (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:¬‖y‖≤R):
    inner ℝ ((actualNormalizedClusterSectorTest F G z).value p)
      ((actualNormalizedClusterSectorTest V G z).value (clusterLeftInsertPoint p y))=0:=by
  by_contra H
  have h1:(actualNormalizedClusterSectorTest F G z).value p≠0:=fun h=>H (by simp [h])
  have h2:(actualNormalizedClusterSectorTest V G z).value (clusterLeftInsertPoint p y)≠0:=fun h=>H (by simp [h])
  have L:=actual_normalized_cluster_support_occupancy F G z R S hF hG hd p h1
  have U:=actual_normalized_cluster_support_occupancy V G z R S hV hG hd (clusterLeftInsertPoint p y) h2
  change clusterOccupancy R ((Fin.cons (α:=fun _=>PhysSpace) y p.2)∘clusterLeftInsertChart a b)=a+1 at U
  rw [cluster_insert_occupancy,L,if_neg hy,add_zero] at U
  omega

theorem actual_cluster_right_pair_outside (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(y:PhysSpace)(hy:¬‖y-z‖≤S):
    inner ℝ ((actualNormalizedClusterSectorTest F G z).value p)
      ((actualNormalizedClusterSectorTest F V z).value (clusterRightInsertPoint p y))=0:=by
  by_contra H
  have h1:(actualNormalizedClusterSectorTest F G z).value p≠0:=fun h=>H (by simp [h])
  have h2:(actualNormalizedClusterSectorTest F V z).value (clusterRightInsertPoint p y)≠0:=fun h=>H (by simp [h])
  have L:=cluster_normalized_right_occupancy F G z R S hF hG hd p h1
  have U:=cluster_normalized_right_occupancy F V z R S hF hV hd (clusterRightInsertPoint p y) h2
  change clusterRightOccupancy z S ((Fin.cons (α:=fun _=>PhysSpace) y p.2)∘clusterRightInsertChart a b)=b+1 at U
  rw [cluster_insert_right_occupancy,L,if_neg hy,add_zero] at U
  omega

theorem cluster_original_density_outside {I:Type*}[Fintype I][DecidableEq I]{n:ℕ}
    (F:PhysicalSectorTest I q n)(V:PhysicalSectorTest I q (n+1))(R:ℝ)
    (hV:∀p∈Function.support V.value,‖p‖≤R)(X:I→PhysSpace)(y:PhysSpace)(hy:¬‖y‖≤R):
    sectDensityJoint F.value V.value (X,y)=0:=by
  unfold sectDensityJoint sectorFieldDensity
  have H(t:Sector n):V.value (X,Fin.cons y t)=0:=by
    by_contra H
    have h:=hV _ H
    apply hy
    exact (norm_le_pi_norm (Fin.cons y t:Sector (n+1)) 0).trans ((le_max_right _ _).trans h)
  simp [H]

theorem actual_cluster_left_phonon_average_all (F:PhysicalSectorTest ι q a)(V:PhysicalSectorTest ι q (a+1))
    (G:PhysicalSectorTest κ q b)(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hV:∀p∈Function.support V.value,‖p‖≤R)
    (hG:∀p∈Function.support G.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (X:(ι⊕κ)→PhysSpace)(y:PhysSpace):
    Real.sqrt ((a:ℝ)+b+1)*
      (∫t,inner ℝ ((actualNormalizedClusterSectorTest F G z).value (X,t))
          ((actualNormalizedClusterSectorTest V G z).value (clusterLeftInsertPoint (X,t) y)) ∂ν (a+b))=
      (Real.sqrt ((a:ℝ)+1)/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*
        ∑π:Equiv.Perm (ι⊕κ),clusterLeftPhononFactor F V G z (X∘π) y:=by
  by_cases hy:‖y‖≤R
  · exact actual_cluster_left_phonon_average F V G z R S hF hV hG hd X y hy
  · simp [actual_cluster_left_pair_outside F V G z R S hF hV hG hd (X,_) y hy,clusterLeftPhononFactor,cluster_original_density_outside F V R hV _ y hy]

theorem actual_cluster_right_phonon_average_all (F:PhysicalSectorTest ι q a)
    (G:PhysicalSectorTest κ q b)(V:PhysicalSectorTest κ q (b+1))(z:PhysSpace)(R S:ℝ)
    (hF:∀p∈Function.support F.value,‖p‖≤R)(hG:∀p∈Function.support G.value,‖p‖≤S)
    (hV:∀p∈Function.support V.value,‖p‖≤S)(hd:0<‖z‖-R-S)
    (X:(ι⊕κ)→PhysSpace)(y:PhysSpace):
    Real.sqrt ((a:ℝ)+b+1)*
      (∫t,inner ℝ ((actualNormalizedClusterSectorTest F G z).value (X,t))
          ((actualNormalizedClusterSectorTest F V z).value (clusterRightInsertPoint (X,t) y)) ∂ν (a+b))=
      (Real.sqrt ((b:ℝ)+1)/(Fintype.card (Equiv.Perm (ι⊕κ)):ℝ))*
        ∑π:Equiv.Perm (ι⊕κ),clusterRightPhononFactor F G V z (X∘π) y:=by
  by_cases hy:‖y-z‖≤S
  · exact actual_cluster_right_phonon_average F G V z R S hF hG hV hd X y hy
  · simp [actual_cluster_right_pair_outside F G V z R S hF hG hV hd (X,_) y hy,clusterRightPhononFactor,cluster_original_density_outside G V S hV _ (y-z) hy]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_left_phonon_average_all
#print axioms NeutralFrohlichFock.actual_cluster_right_phonon_average_all
